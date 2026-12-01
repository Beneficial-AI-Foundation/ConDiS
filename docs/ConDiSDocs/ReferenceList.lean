import VersoManual
import VersoBlueprint
import ConDiSDocs.Bibliography

/-! Reference lists for the manual. `{pageReferences}` lists the papers cited on the page it
stands on; `{allReferences}` lists every paper of `ConDiSDocs.Bibliography`, on the page
"References". -/

open Verso Genre Manual Doc Elab Lean
open Informal.Commands (BibliographyEntry)

/-- One `BibliographyEntry` term for each paper declared with `@[bib]`. -/
def bibEntryTerms : DocElabM (Array Term) := do
  (Informal.Cite.allBibEntries (← getEnv)).toArray.mapM fun (label, decl) =>
    `(Informal.Commands.BibliographyEntry.mk $(quote label) $(mkIdent decl))

block_extension Block.pageReferences (entries : List BibliographyEntry) where
  data := toJson entries
  traverse _ _ _ := pure none
  toTeX := none
  toHtml := some fun goI _ _ data _ => do
    let .ok entries := fromJson? (α := List BibliographyEntry) data
      | pure .empty
    let state ← Verso.Doc.Html.HtmlT.state
    -- A citation records the link `page#anchor` of its place; `page` is this page's part of it.
    let page := Verso.Multi.Path.relativeLink (← Verso.Doc.Html.HtmlT.context).path
    let citedHere (entry : BibliographyEntry) : Bool :=
      match Informal.TraversalIndex.CitationUsages.data? state entry.label with
      | some usage => usage.uses.any fun use => (use.href.splitOn "#").head! == page
      | none => false
    let cited := (entries.filter citedHere).toArray.qsort
      (fun a b => a.citation.sortKey < b.citation.sortKey)
    if cited.isEmpty then
      pure .empty
    else
      let tag := Verso.Output.Html.tag
      let rows ← cited.mapM fun entry => do
        pure <| tag "li" #[] (← entry.citation.bibHtml goI)
      pure <| tag "div" #[("class", "page-refs")] (.seq #[
        tag "p" #[("class", "page-refs-title")] (.text true "References"),
        tag "ul" #[("class", "page-refs-list")] (.seq rows)])

/-- The papers cited on the page this line stands on, as full entries under the label
"References". The list follows the citations: a page without citations gets nothing. -/
@[block_command]
def pageReferences : BlockCommandOf Unit
  | () => do
    let entries ← bibEntryTerms
    ``(Block.other
      (Block.pageReferences ([$entries,*] : List Informal.Commands.BibliographyEntry)) #[])

/-- Every paper of `ConDiSDocs.Bibliography`, each with the places that cite it. Citations in
the text link to the entries of this list. -/
@[block_command]
def allReferences : BlockCommandOf Unit
  | () => do
    let entries ← bibEntryTerms
    ``(Block.other
      (Informal.Commands.Block.bibliography
        (Informal.Commands.BibliographyData.mk
          (entries := ([$entries,*] : List Informal.Commands.BibliographyEntry)))) #[])
