import CubicalNativeCheckedTermSystems
import CubicalUniverseSourceEquality

namespace NatCubical.Glue.Sections.ReflectedTelescope.DependentPiSigma.UniverseComposition.CheckedRussellSystems

open LexicalRussell.Direct.CutSource.CheckedTermSystems (face intersection inclusion selectOn)
open FormationCompiler (Derivation)
open MixedSubstitution (Code)

variable {c : Presheaf.{0}} {n : Nat} {scope : Telescope c n} {width : Nat} {registry : Conversions}

def restrictCode {original common : Face c} (term : CodeTerm (.face scope original))
    (contained : ∀ {d} {site : c.At d}, common.holds site → original.holds site) :
    CodeTerm (.face scope common) :=
  .substitute (.face scope common) (Code.factor (.face scope original) (inclusion common original contained)) term

/-- Each written small code is checked in its own face context.
Overlap equations concern the actual scoped cuts at their common
face, in the original recursive universe code syntax. -/
structure System (registry : Conversions) (scope : Telescope c n) (guards : Fin width → WrittenFace scope) where
  rows : ∀ i, CodeTerm (.face scope (face guards i))
  codes : ∀ i, Map (face guards i).context Codes
  checked : ∀ i, Elaborates registry (rows i) (codes i)
  covers : ∀ {d} (point : c.At d), ∃ i, (face guards i).holds point
  overlap : ∀ i j, CodeEquation registry (scope := .face scope (intersection (face guards i) (face guards j)))
    (restrictCode (rows i) (fun active => active.1)) (restrictCode (rows j) (fun active => active.2))

variable {guards : Fin width → WrittenFace scope} (system : System registry scope guards)

theorem restrictCode_checks {original common : Face c} {term : CodeTerm (.face scope original)}
    {value : Map original.context Codes} (checked : Elaborates registry term value)
    (contained : ∀ {d} {site : c.At d}, common.holds site → original.holds site) :
    Elaborates registry (restrictCode term contained) ((inclusion common original contained).thenMap value) :=
  .substitute _ _ checked

private theorem overlap_value (i j : Fin width) {d : Nat} (site : c.At d)
    (first : (face guards i).holds site) (next : (face guards j).holds site) :
    (system.codes i).apply ⟨site, first⟩ = (system.codes j).apply ⟨site, next⟩ := by
  let common := intersection (face guards i) (face guards j)
  let point : common.context.At d := ⟨site, first, next⟩
  have read := (system.overlap i j).interpretation_eq (restrictCode_checks (system.checked i) _)
    (restrictCode_checks (system.checked j) _)
  exact congrArg (fun map => map.apply point) read

private def selectedValue (site : c.At d) : Codes.At d :=
  let i := selectOn guards site (system.covers site)
  (system.codes i.val).apply ⟨site, i.property⟩

/-- Assemble the complete Russell code at the original context by
the finite first-guard search, retaining naturality even when a
restriction changes that choice. -/
def assemble : Map c Codes where
  apply := selectedValue system
  natural site sub := by
    let i := selectOn guards site (system.covers site)
    let j := selectOn guards (c.restrict site sub) (system.covers (c.restrict site sub))
    exact ((system.codes i.val).natural ⟨site, i.property⟩ sub).trans
      (overlap_value system i.val j.val _ ((face guards i.val).stable i.property sub) j.property)

theorem branch_read (i : Fin width) : (forgetFace (face guards i)).thenMap (assemble system) = system.codes i := by
  apply Map.equal_of_apply_eq
  intro d point
  let chosen := selectOn guards point.val (system.covers point.val)
  exact overlap_value system chosen.val i point.val chosen.property point.property

theorem unique (candidate : Map c Codes)
    (reads : ∀ i, (forgetFace (face guards i)).thenMap candidate = system.codes i) : candidate = assemble system := by
  apply Map.equal_of_apply_eq
  intro d point
  let chosen := selectOn guards point (system.covers point)
  exact congrArg (fun map => map.apply ⟨point, chosen.property⟩) (reads chosen.val)

/-- Russell type-use decodes exactly the assembled code, and
restriction to any original branch preserves its chosen Kan
operation as part of the literal fibrant family. -/
def formed : Derivation c (Russell.decodeFibrant (assemble system)) :=
  DependentRussell.form (assemble system)

theorem branch_decoded (i : Fin width) :
    (Russell.decodeFibrant (assemble system)).reindex (forgetFace (face guards i)) =
      Russell.decodeFibrant (system.codes i) :=
  ((⟨Russell.decoded, Russell.decodedKan⟩ : Fibrant.{1,0} Codes).reindex_compose
    (assemble system) (forgetFace (face guards i))).trans (congrArg Russell.decodeFibrant (branch_read system i))

/-- The computed system reads back as a certified native small code
at the original context. The source system retains both the
original typed derivations and the comparisons that justify gluing. -/
def emit : CodeTerm scope := .written (.code (assemble system))

theorem emit_checks : Elaborates registry (emit system) (assemble system) :=
  .written _ rfl

variable {otherWidth : Nat} {other : Fin otherWidth → WrittenFace scope}

/-- Different original written covers return the same code from
actual source equations of every mixed overlap. -/
theorem cross_cover (next : System registry scope other)
    (overlaps : ∀ i j, CodeEquation registry (scope := .face scope (intersection (face guards i) (face other j)))
      (restrictCode (system.rows i) (fun active => active.1))
      (restrictCode (next.rows j) (fun active => active.2))) :
    assemble system = assemble next := by
  apply Map.equal_of_apply_eq
  intro d point
  let left := selectOn guards point (system.covers point)
  let right := selectOn other point (next.covers point)
  let common := intersection (face guards left.val) (face other right.val)
  let site : common.context.At d := ⟨point, left.property, right.property⟩
  have overlap := (overlaps left.val right.val).interpretation_eq
    (restrictCode_checks (system.checked left.val) _) (restrictCode_checks (next.checked right.val) _)
  exact congrArg (fun map => map.apply site) overlap

theorem cross_cover_decoded (next : System registry scope other)
    (overlaps : ∀ i j, CodeEquation registry (scope := .face scope (intersection (face guards i) (face other j)))
      (restrictCode (system.rows i) (fun active => active.1))
      (restrictCode (next.rows j) (fun active => active.2))) :
    Russell.decodeFibrant (assemble system) = Russell.decodeFibrant (assemble next) :=
  congrArg Russell.decodeFibrant (cross_cover system next overlaps)

section Reindex

variable {new : Presheaf.{0}} (target : Telescope new targetCount) {change : Map new c}
  (substitution : Code new scope change)

def movedGuards (i : Fin width) : WrittenFace target := (guards i).substitute target substitution

private theorem movedFace (i : Fin width) :
    face (movedGuards (guards := guards) target substitution) i = (face guards i).pull change :=
  congrArg DependentKan.Exterior.face ((guards i).interpret_substitute target substitution)

private theorem movedActive (i : Fin width) (point : new.At d)
    (active : (face (movedGuards (guards := guards) target substitution) i).holds point) :
    (face guards i).holds (change.apply point) := by
  rw [movedFace target substitution i] at active
  exact active

def movedBranchMap (i : Fin width) :
    Map (face (movedGuards (guards := guards) target substitution) i).context (face guards i).context where
  apply point := ⟨change.apply point.val, movedActive target substitution i point.val point.property⟩
  natural point map := Subtype.ext (change.natural point.val map)

def movedBranch (i : Fin width) : CodeTerm (.face target (face (movedGuards (guards := guards) target substitution) i)) :=
  .substitute _ (Code.factor (.face scope (face guards i)) (movedBranchMap target substitution i)) (system.rows i)

theorem movedBranch_checks (i : Fin width) :
    Elaborates registry (movedBranch system target substitution i)
      ((movedBranchMap target substitution i).thenMap (system.codes i)) :=
  .substitute _ _ (system.checked i)

include system in
private theorem movedCover (point : new.At d) :
    ∃ i, (face (movedGuards (guards := guards) target substitution) i).holds point := by
  obtain ⟨i, active⟩ := system.covers (change.apply point)
  refine ⟨i, ?_⟩
  rw [movedFace target substitution i]
  exact active

private def movedValue (point : new.At d) : Codes.At d :=
  let chosen := selectOn (movedGuards (guards := guards) target substitution) point (movedCover system target substitution point)
  ((movedBranchMap target substitution chosen.val).thenMap (system.codes chosen.val)).apply ⟨point, chosen.property⟩

private theorem movedValue_eq (point : new.At d) :
    movedValue system target substitution point = (assemble system).apply (change.apply point) :=
  let chosen := selectOn (movedGuards (guards := guards) target substitution) point (movedCover system target substitution point)
  (congrArg (fun map => map.apply ((movedBranchMap target substitution chosen.val).apply ⟨point, chosen.property⟩))
    (branch_read system chosen.val)).symm

/-- Evaluate the moved code by independently searching the changed
guards, and read the chosen branch's actual rechecked code. -/
def reassemble : Map new Codes where
  apply := movedValue system target substitution
  natural point sub :=
    (congrArg (fun value => Codes.restrict value sub) (movedValue_eq system target substitution point)).trans
      (((change.thenMap (assemble system)).natural point sub).trans
        (movedValue_eq system target substitution (new.restrict point sub)).symm)

theorem assemble_substitute :
    reassemble system target substitution = change.thenMap (assemble system) :=
  Map.equal_of_apply_eq (movedValue_eq system target substitution)

theorem reassembled_decoded :
    Russell.decodeFibrant (reassemble system target substitution) =
      (Russell.decodeFibrant (assemble system)).reindex change :=
  (congrArg Russell.decodeFibrant (assemble_substitute system target substitution)).trans
    ((⟨Russell.decoded, Russell.decodedKan⟩ : Fibrant.{1,0} Codes).reindex_compose (assemble system) change).symm

theorem movedBranch_read (i : Fin width) :
    (forgetFace (face (movedGuards (guards := guards) target substitution) i)).thenMap
        (reassemble system target substitution) =
      (movedBranchMap target substitution i).thenMap (system.codes i) := by
  rw [assemble_substitute]
  apply Map.equal_of_apply_eq
  intro d point
  exact congrArg (fun map => map.apply ((movedBranchMap target substitution i).apply point)) (branch_read system i)

end Reindex
end NatCubical.Glue.Sections.ReflectedTelescope.DependentPiSigma.UniverseComposition.CheckedRussellSystems
