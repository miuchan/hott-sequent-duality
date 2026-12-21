import SyntacticCwFHammockPrefixFiltration

namespace SyntacticCwF.Hammock.PrefixFiltrationAssembly

open NatCubical.Glue.Sections
open PrincipalMatching (SortCategory)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels
open RoofLocalization (Transformation)
open GuardedCarrierReflection.LocalizedEquivalence (compose)
open SignatureSimplicialRealization (Simplicial)
open SignatureSimplicialDiagramMapping (Diagram transformation_ext)
open SignatureSimplicialRepresentableWeight (diagram space)
open SignatureSimplicialWeightSkeleta (restrictTo intoSubobject subobjectInclusion)
open Word.FinalForward (before)

universe u
noncomputable section

variable {C : SortCategory.{u,u}} (M : Marking C) (X : C.Obj)

private abbrev W := RepresentableWeight.weight M X

abbrev stage (width : Nat) := restrictTo (W M X) (PrefixFiltration.shapes M X width)

abbrev intoWeight (width : Nat) := intoSubobject (W M X) (PrefixFiltration.shapes M X width)

/-- Increasing the horizontal width keeps each source, reduced prefix
    and represented trailing arrow in place. -/
def inclusion {i j : Nat} (le : i ≤ j) :
    Transformation (stage M X i) (stage M X j) :=
  subobjectInclusion (W M X) (fun _ stays => Nat.le_trans stays le)

theorem inclusion_reads {i j : Nat} (le : i ≤ j) :
    compose (inclusion M X le) (intoWeight M X j) = intoWeight M X i := rfl

theorem inclusion_comp {i j k : Nat} (before : i ≤ j) (after : j ≤ k) :
    compose (inclusion M X before) (inclusion M X after) =
      inclusion M X (Nat.le_trans before after) := rfl

variable {F G : Diagram.{u,u} C} (move : Transformation F G) (bottom : Transformation (diagram (W M X)) G)

/-- A strict lift at one actual prefix width. -/
structure Lift (width : Nat) where
  map : Transformation (stage M X width) F
  over : compose map move = compose (intoWeight M X width) bottom

/-- Coherent choices on consecutive actual widths starting at any
    prescribed finite chart, such as the moving cut chart at width two. -/
structure Tower (start : Nat) where
  lift : ∀ n, Lift M X move bottom (start+n)
  retains : ∀ n, compose (inclusion M X (Nat.le_succ (start+n))) (lift (n+1)).map = (lift n).map

section Successors

variable {start : Nat} (initial : Lift M X move bottom start)
  (successor : ∀ (n : Nat) (old : Lift M X move bottom (start+n)),
    { next : Lift M X move bottom (start+n+1) //
      compose (inclusion M X (Nat.le_succ (start+n))) next.map = old.map })

private def lifts : ∀ n, Lift M X move bottom (start+n)
  | 0 => initial
  | n+1 => (successor n (lifts n)).val

/-- An explicit successor lift preserving the previous width suffices
    to build the coherent tower by recursion. -/
def fromSuccessors : Tower M X move bottom start :=
  ⟨lifts M X move bottom initial successor, fun n => (successor n (lifts M X move bottom initial successor n)).property⟩

theorem fromSuccessors_initial :
    (fromSuccessors M X move bottom initial successor).lift 0 = initial := rfl

end Successors

variable {start : Nat} (tower : Tower M X move bottom start)

private theorem agree_at {i j : Nat} (le : i ≤ j) (Y : C.Obj) {d : Nat}
    (x : ((stage M X (start+i)).obj Y).grade d) :
    ((tower.lift j).map.component Y).apply ⟨x.val, Nat.le_trans x.property (Nat.add_le_add_left le start)⟩ =
      ((tower.lift i).map.component Y).apply x := by
  induction j with
  | zero =>
    have same := Nat.eq_zero_of_le_zero le
    subst i
    rfl
  | succ j ih =>
    obtain same | earlier := Nat.eq_or_lt_of_le le
    · subst i
      rfl
    · have bound := Nat.le_of_lt_succ earlier
      exact (congrArg (fun t => (t.component Y).apply ⟨x.val, Nat.le_trans x.property (Nat.add_le_add_left bound start)⟩)
        (tower.retains j)).trans (ih bound)

theorem agrees {i j : Nat} (le : i ≤ j) :
    compose (inclusion M X (Nat.add_le_add_left le start)) (tower.lift j).map = (tower.lift i).map :=
  transformation_ext fun Y => Simplicial.Map.ext fun x => agree_at M X move bottom tower le Y x

private def atWidth (Y : C.Obj) {n : Nat} (x : (space (W M X) Y).grade n) : (F.obj Y).grade n :=
  ((tower.lift (before x.1).length).map.component Y).apply ⟨x, Nat.le_add_left _ start⟩

/-- Assemble the compatible lifts on all original prefixes, choosing
    each width directly from its actual reduced prefix. Ordinal
    restrictions never increase that length. -/
def assemble : Transformation (diagram (W M X)) F where
  component Y := ⟨atWidth M X move bottom tower Y, fun a x => by
    let t := (before x.1).length
    let y := (space (W M X) Y).restrict a x
    let smaller := (before y.1).length
    have decay : smaller ≤ t := PrefixFiltration.restrict_length M X a x.1
    exact (agree_at M X move bottom tower decay Y ⟨y, Nat.le_add_left smaller start⟩).symm.trans
      (((tower.lift t).map.component Y).natural a ⟨x, Nat.le_add_left t start⟩)⟩
  natural f := Simplicial.Map.ext fun x =>
    congrArg (fun t => t.apply ⟨x, Nat.le_add_left _ start⟩)
      ((tower.lift (before x.1).length).map.natural f)

theorem assemble_over : compose (assemble M X move bottom tower) move = bottom :=
  transformation_ext fun Y => Simplicial.Map.ext fun x =>
    congrArg (fun t => (t.component Y).apply ⟨x, Nat.le_add_left _ start⟩)
      (tower.lift (before x.1).length).over

/-- The assembled map restricts to every exact original stage lift,
    including the given initial width. -/
theorem assemble_reads (i : Nat) :
    compose (intoWeight M X (start+i)) (assemble M X move bottom tower) = (tower.lift i).map := by
  apply transformation_ext
  intro Y
  apply Simplicial.Map.ext
  intro n x
  let d := (before x.val.1).length
  let j := max d i
  have fromNamed := agree_at M X move bottom tower (show d ≤ j from Nat.le_max_left _ _) Y
    ⟨x.val, Nat.le_add_left d start⟩
  have fromStage := agree_at M X move bottom tower (show i ≤ j from Nat.le_max_right _ _) Y x
  exact fromNamed.symm.trans fromStage

/-- The full map is uniquely determined by its reads on these
    bounded original prefixes. -/
theorem assemble_unique (map : Transformation (diagram (W M X)) F)
    (reads : ∀ i, compose (intoWeight M X (start+i)) map = (tower.lift i).map) :
    map = assemble M X move bottom tower :=
  transformation_ext fun Y => Simplicial.Map.ext fun x =>
    congrArg (fun t => (t.component Y).apply ⟨x, Nat.le_add_left _ start⟩) (reads (before x.1).length)

end
end SyntacticCwF.Hammock.PrefixFiltrationAssembly
