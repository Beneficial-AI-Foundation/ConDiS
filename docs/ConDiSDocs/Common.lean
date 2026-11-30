import VersoManual
import VersoBlueprint

/-! Display titles for the manual's Blueprint definitions and theorems. -/

open Verso Genre Manual Doc Elab ArgParse Lean

/-- Stable Blueprint label and mathematical title of the following atom. -/
structure AtomTitle where
  label : String
  title : String
deriving Inhabited

instance {m : Type → Type} [Monad m] [MonadError m] : FromArgs AtomTitle m where
  fromArgs := AtomTitle.mk <$> .positional `label .string <*> .positional `title .string

block_extension Block.atomTitle (label title : String) where
  data := toJson (label, title)
  traverse _ _ _ := pure none
  toTeX := none
  toHtml := some <| fun _ _ _ data _ => do
    let (label, title) := (fromJson? (α := String × String) data).toOption.getD ("", "")
    pure <| Verso.Output.Html.tag "strong" #[("class", "atom-title"), ("data-for", label)]
      (.text true title)

/-- Attach a readable title to a numbered Blueprint definition or theorem. -/
@[directive]
def defTitle : DirectiveExpanderOf AtomTitle
  | args, _ => ``(Block.other (Block.atomTitle $(quote args.label) $(quote args.title)) #[])
