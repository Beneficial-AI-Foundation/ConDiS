import VersoManual
import VersoBlueprint

/-! The papers the manual cites. Each entry has a label for `Informal.citet` and
`Informal.citep`. `ConDiSDocs.ReferenceList` lists them: all of them on the page
"References", and on each page the ones cited there. -/

open Verso.Genre Manual

@[bib "GHKKP25"]
def GHKKP25 : Verso.Genre.Manual.Bibliography.Citable := .inProceedings
  { title := inlines!"A Framework for Witness Encryption from Linearly Verifiable SNARKs and Applications"
  , authors := #[inlines!"Sanjam Garg", inlines!"Mohammad Hajiabadi", inlines!"Dimitris Kolonelos", inlines!"Abhiram Kothapalli", inlines!"Guru-Vamsi Policharla"]
  , year := 2025
  , booktitle := inlines!"CRYPTO 2025"
  , url := some "https://eprint.iacr.org/2025/1364" }

@[bib "GGSW13"]
def GGSW13 : Verso.Genre.Manual.Bibliography.Citable := .inProceedings
  { title := inlines!"Witness Encryption and its Applications"
  , authors := #[inlines!"Sanjam Garg", inlines!"Craig Gentry", inlines!"Amit Sahai", inlines!"Brent Waters"]
  , year := 2013
  , booktitle := inlines!"STOC 2013"
  , url := some "https://eprint.iacr.org/2013/258" }

@[bib "BLS01"]
def BLS01 : Verso.Genre.Manual.Bibliography.Citable := .inProceedings
  { title := inlines!"Short Signatures from the Weil Pairing"
  , authors := #[inlines!"Dan Boneh", inlines!"Ben Lynn", inlines!"Hovav Shacham"]
  , year := 2001
  , booktitle := inlines!"ASIACRYPT 2001"
  , url := some "https://doi.org/10.1007/3-540-45682-1_30" }

@[bib "BF01"]
def BF01 : Verso.Genre.Manual.Bibliography.Citable := .inProceedings
  { title := inlines!"Identity-Based Encryption from the Weil Pairing"
  , authors := #[inlines!"Dan Boneh", inlines!"Matthew Franklin"]
  , year := 2001
  , booktitle := inlines!"CRYPTO 2001"
  , url := some "https://eprint.iacr.org/2001/090" }

@[bib "GMR23"]
def GMR23 : Verso.Genre.Manual.Bibliography.Citable := .inProceedings
  { title := inlines!"tlock: Practical Timelock Encryption from Threshold BLS"
  , authors := #[inlines!"Nicolas Gailly", inlines!"Kelsey Melissaris", inlines!"Yolan Romailler"]
  , year := 2023
  , booktitle := inlines!"IACR Cryptology ePrint Archive, Paper 2023/189"
  , url := some "https://eprint.iacr.org/2023/189" }

@[bib "KZG10"]
def KZG10 : Verso.Genre.Manual.Bibliography.Citable := .inProceedings
  { title := inlines!"Constant-Size Commitments to Polynomials and Their Applications"
  , authors := #[inlines!"Aniket Kate", inlines!"Gregory M. Zaverucha", inlines!"Ian Goldberg"]
  , year := 2010
  , booktitle := inlines!"ASIACRYPT 2010"
  , url := some "https://doi.org/10.1007/978-3-642-17373-8_11" }

@[bib "BB04"]
def BB04 : Verso.Genre.Manual.Bibliography.Citable := .inProceedings
  { title := inlines!"Short Signatures Without Random Oracles"
  , authors := #[inlines!"Dan Boneh", inlines!"Xavier Boyen"]
  , year := 2004
  , booktitle := inlines!"EUROCRYPT 2004"
  , url := some "https://eprint.iacr.org/2004/171" }

@[bib "Ped91"]
def Ped91 : Verso.Genre.Manual.Bibliography.Citable := .inProceedings
  { title := inlines!"Non-Interactive and Information-Theoretic Secure Verifiable Secret Sharing"
  , authors := #[inlines!"Torben Pryds Pedersen"]
  , year := 1991
  , booktitle := inlines!"CRYPTO '91"
  , url := some "https://doi.org/10.1007/3-540-46766-1_9" }

@[bib "FS86"]
def FS86 : Verso.Genre.Manual.Bibliography.Citable := .inProceedings
  { title := inlines!"How To Prove Yourself: Practical Solutions to Identification and Signature Problems"
  , authors := #[inlines!"Amos Fiat", inlines!"Adi Shamir"]
  , year := 1986
  , booktitle := inlines!"CRYPTO '86"
  , url := some "https://doi.org/10.1007/3-540-47721-7_12" }

@[bib "Sha79"]
def Sha79 : Verso.Genre.Manual.Bibliography.Citable := .article
  { title := inlines!"How to Share a Secret"
  , authors := #[inlines!"Adi Shamir"]
  , journal := inlines!"Communications of the ACM"
  , year := 1979
  , month := some inlines!"November"
  , volume := inlines!"22"
  , number := inlines!"11"
  , pages := some (612, 613)
  , url := some "https://doi.org/10.1145/359168.359176" }

@[bib "BL88"]
def BL88 : Verso.Genre.Manual.Bibliography.Citable := .inProceedings
  { title := inlines!"Generalized Secret Sharing and Monotone Functions"
  , authors := #[inlines!"Josh Benaloh", inlines!"Jerry Leichter"]
  , year := 1988
  , booktitle := inlines!"CRYPTO '88"
  , url := some "https://doi.org/10.1007/0-387-34799-2_3" }
