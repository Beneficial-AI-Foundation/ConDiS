import VersoManual
import VersoBlueprint
import ConDiSDocs.Bibliography

/-! Mathematical titles, cryptographic algorithms, and checked Lean excerpts for the manual. -/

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

/-- Hover explanations of the pages, by key. A page writes `{tip "key"}[phrase]`. They carry
what a statement does not cover, so that the page itself stays short. -/
def tipTexts : List (String × String) := [
  ("model",
    "An abstract pairing. The hash functions, the commitment and the cipher are parameters " ++
    "of the statements. No theorem relates the model to the cryptography the program runs."),
  ("game",
    "The game differs from Deposit in the payload key and in the leaves outside E. No " ++
    "theorem relates the two."),
  ("program",
    "Code the program runs, shown for comparison with the model. No theorem relates the two."),
  ("program-thm",
    "These statements are about the program's own code, not about the model: the editor, the " ++
    "frame codec and the scalar filter."),
  ("exec-scheme",
    "Lock Secret and the Ledger run execDepositWithCoins and execDisclose, the program's own " ++
    "code. No theorem relates them to these three algorithms."),
  ("demo-key",
    "The secret key is computed from the public text ConDiS.DemoOracleKey|name. The program " ++
    "holds every key and signs for every authority."),
  ("time-source",
    "In the app: the program itself. It signs the time of its own clock, which the user can " ++
    "move, with a demo key. The Lean names say Beacon."),
  ("lean-names",
    "The Lean names say Snark and R1cs. They are older than the proof the program uses: a " ++
    "Fiat-Shamir sigma protocol over Pedersen commitments, not a zkSNARK, and no R1CS."),
  ("setup",
    "In the app the program draws the setup scalar itself when it starts, and it keeps the " ++
    "committed values."),
  ("delta-hours",
    "The Lean parameter is named deltaHours. The program passes seconds."),
  ("sig-tag",
    "In the app the tag is the identifier of the secret's blob."),
  ("cdh-limits",
    "The point ag stands for the hash of the one message to forge on, and xg for the public " ++
    "key. The adversary sees no signature: this is not unforgeability under chosen messages."),
  ("sdh",
    "The pair (−z, (τ−z)⁻¹·g₁) solves the strong Diffie-Hellman problem for τ. The Lean " ++
    "statement is the identity alone."),
  ("ideal-key",
    "Deposit derives the payload key from the shared scalar, as KDF(k₀). The game samples it " ++
    "independently. No theorem bridges the difference."),
  ("ideal-leaf",
    "WEnc computes the masked share as x + H₂(r·T). The game replaces it by a uniform " ++
    "scalar. No theorem bridges the difference."),
  ("advantage",
    "The difference between the probabilities that the adversary answers 1 when one secret " ++
    "is locked and when the other is."),
  ("hybrid-terms",
    "G₁⁰ and M differ only in the encrypted payload; M and G₀⁰ only in the commitment shown. " ++
    "No theorem bounds either distance by an advantage against the cipher or the commitment."),
  ("bytes",
    "The bytes of a frame (frameToBytes) have no decoder and no theorem. The running program " ++
    "calls only the blob encoder, to report a size."),
  ("layout",
    "The statement is about the computed layout, a list of placed nodes with their statuses. " ++
    "The SVG and HTML text drawn from it has no theorem."),
  ("sampler-loop",
    "The program draws 32 bytes from the operating system until the filter accepts. That " ++
    "loop, and the uniformity of those bytes, are outside the theorem."),
  ("priv-neg",
    "No code signs the negative literal, so a negated Private Proof is never met."),
  ("pub-neg",
    "The checker signs the negative literal only after trying every answer of the range and " ++
    "finding none: never for a code, and for a factor only when t ≤ 5001."),
  ("hash-tag",
    "The first three bytes of a SHA-256 hash of w, read as a number modulo 1000.")
]

structure TipText where
  key : String
deriving Inhabited

instance {m : Type → Type} [Monad m] [MonadError m] : FromArgs TipText m where
  fromArgs := TipText.mk <$> .positional `key .string

inline_extension Inline.tip (text : String) where
  data := toJson text
  traverse _ _ _ := pure none
  toTeX := some fun go _ _ contents => contents.mapM go
  toHtml := some fun go _ data contents => do
    let text := (fromJson? (α := String) data).toOption.getD ""
    pure <| Verso.Output.Html.tag "span"
      #[("class", "tip-text"), ("data-tip", text), ("tabindex", "0")]
      (.seq (← contents.mapM go))

/-- A phrase with a hover explanation: `{tip "key"}[phrase]`, with the text for `key` taken from
`tipTexts`. The text goes in the `data-tip` attribute, which `manual.js` shows in one bubble, as
the app's page does. -/
@[role]
def tip : RoleExpanderOf TipText
  | args, contents => do
    let some text := tipTexts.lookup args.key
      | throwError "no hover text for the key '{args.key}' in `tipTexts`"
    let contents ← contents.mapM elabInline
    ``(Inline.other (Inline.tip $(quote text)) #[$contents,*])

structure LeanPillCaption where
  declaration : String
deriving Inhabited

instance {m : Type → Type} [Monad m] [MonadError m] : FromArgs LeanPillCaption m where
  fromArgs := LeanPillCaption.mk <$> .positional `declaration .string

block_extension Block.leanPillCaption (declaration : String) where
  data := toJson declaration
  traverse _ _ _ := pure none
  toTeX := some fun _ goB _ _ contents => contents.mapM goB
  toHtml := some fun _ goB _ data contents => do
    let name := (fromJson? (α := String) data).toOption.getD ""
    let tag := Verso.Output.Html.tag
    let pill := tag "span" #[("class", "lean-pill")] (.text true "Lean")
    let caption := tag "span" #[("class", "lean-caption")] (.text true name)
    let summary := tag "summary" #[] (.seq #[pill, caption])
    pure <| tag "details" #[("class", "lean-source")] (.seq (#[summary] ++ (← contents.mapM goB)))

/-- A "Lean" pill that opens the checked source excerpt it contains. -/
@[directive]
def leanPillCaption : DirectiveExpanderOf LeanPillCaption
  | cfg, contents => do
    let contents ← contents.mapM elabBlock
    ``(Block.other (Block.leanPillCaption $(quote cfg.declaration)) #[$contents,*])

block_extension Block.gameGrid where
  data := Json.null
  traverse _ _ _ := pure none
  toTeX := some fun _ goB _ _ contents => contents.mapM goB
  toHtml := some fun _ goB _ _ contents => do
    pure <| Verso.Output.Html.tag "div" #[("class", "game-grid")] (.seq (← contents.mapM goB))

/-- Group related cryptographic algorithms or games. -/
@[directive]
def gameGrid : DirectiveExpanderOf Unit
  | (), contents => do
    let contents ← contents.mapM elabBlock
    ``(Block.other Block.gameGrid #[$contents,*])

structure GameCell where
  title : String
  kind : Option String
  initiallyOpen : Bool
deriving Inhabited, ToJson, FromJson

instance {m : Type → Type} [Monad m] [MonadError m] [Lean.Elab.MonadInfoTree m]
    [MonadResolveName m] [MonadEnv m] [MonadLiftT CoreM m] : FromArgs GameCell m where
  fromArgs := GameCell.mk <$> .positional `title .string <*> .named `kind .string true
    <*> .namedD `open .bool true

block_extension Block.gameCell (title : String) (kind : Option String) (initiallyOpen : Bool) where
  data := toJson (GameCell.mk title kind initiallyOpen)
  traverse _ _ _ := pure none
  toTeX := some fun _ goB _ _ contents => contents.mapM goB
  toHtml := some fun _ goB _ data contents => do
    let cell := (fromJson? (α := GameCell) data).toOption.getD default
    let tag := Verso.Output.Html.tag
    let title := tag "code" #[("class", "bp_math inline"), ("data-bp-tex-prelude-id", "default")]
      (.text true cell.title)
    let attrs := #[("class", "game-cell"), ("data-kind", cell.kind.getD "game")]
    let attrs := if cell.initiallyOpen then attrs.push ("open", "") else attrs
    pure <| tag "details" attrs (.seq #[
      tag "summary" #[("class", "game-cell-header")] title,
      tag "div" #[("class", "game-cell-body")] (.seq (← contents.mapM goB))])

/-- An algorithm or game with a mathematical title and a foldable body. -/
@[directive]
def gameCell : DirectiveExpanderOf GameCell
  | cfg, contents => do
    let contents ← contents.mapM elabBlock
    ``(Block.other (Block.gameCell $(quote cfg.title) $(quote cfg.kind) $(quote cfg.initiallyOpen))
      #[$contents,*])
