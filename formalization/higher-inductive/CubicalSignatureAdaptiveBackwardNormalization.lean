import CubicalSignatureFullModelRowReflection

namespace NatCubical.Glue.Sections.PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels.BackwardNormalization

open Signature LedgerIteration ConstructorCharts ScheduledTarget
open RoofLocalization (Model Strict Inverse)
open RoofNerves (pullback_rows_agree)
open DeclarativeRaw.Named (Names)
open RawPrefixRecovery.Models (Rows)

universe m u v

variable {J : SortCategory.{m,m}} {S : DirectedStages.{m}} {C : DiagramChain.{m,m,m,m} S J}
  {SortLabel VarLabel Token Root Label : Type m} {sorts : Names SortLabel J.Obj} {sortEq : DecidableEq J.Obj}
  {table : Table SortLabel VarLabel Token Root Label} {header : Table.Checked sorts table}
  {body : Body (J := J) table} {I : Type m} {parts : I → Prefix (C := C) header body}
  (covers : Cover header body parts) (cof : Cofibrations)

set_option hygiene false in
local notation "Models" => Model covers sortEq
set_option hygiene false in
local notation "Sep" => FullModelRowReflection.separatedCategory covers sortEq
set_option hygiene false in
local notation "Objects" => (Sep).Obj
set_option hygiene false in
local notation "Written" => (stage (sortEq := sortEq) covers).written

section Pullback

variable {a b c : Objects} (f : (Sep).Hom a c) (g : (Sep).Hom b c)

set_option hygiene false in
local notation "Functional" => (c.val.full.1.functional : TargetEvaluation.Functional c.val.rows)
set_option hygiene false in
local notation "Paired" => DemandInterpretation.Pullback.records f.rows g.rows (Functional)

private theorem row_ext {op : header.signature.Operation}
    {left right : DemandInterpretation.Pullback.Row (f := f.carrier) (g := g.carrier)
      (x := a.val.rows) (y := b.val.rows) op}
    (first : left.left = right.left) (next : left.right = right.right) : left = right := by
  cases left
  cases right
  cases first
  cases next
  rfl

/-- The input-paired pullback of separated models is again separated. -/
noncomputable def pullback : Objects where
  val := ⟨DiagramPullback.diagram f.carrier g.carrier, Paired,
    ⟨DemandInterpretation.Pullback.full f.rows g.rows (Functional) a.val.full.1 b.val.full.1,
      ConsequentLaws.pullback_computes (Written) f.rows g.rows (Functional) a.val.full.2 b.val.full.2⟩⟩
  property := by
    intro op first next same
    apply row_ext covers f g
    · exact a.property first.left next.left (fun slot => congrArg (fun pair => pair.val.1) (same slot))
    · exact b.property first.right next.right (fun slot => congrArg (fun pair => pair.val.2) (same slot))

noncomputable def projectionLeft : (Sep).Hom (pullback covers f g) a :=
  ⟨DiagramPullback.left f.carrier g.carrier, DemandInterpretation.Pullback.leftRows f.rows g.rows (Functional)⟩

noncomputable def projectionRight : (Sep).Hom (pullback covers f g) b :=
  ⟨DiagramPullback.right f.carrier g.carrier, DemandInterpretation.Pullback.rightRows f.rows g.rows (Functional)⟩

theorem pullback_square :
    (Sep).thenDo (projectionLeft covers f g) f = (Sep).thenDo (projectionRight covers f g) g :=
  Strict.ext covers (DiagramPullback.commutes f.carrier g.carrier)
    (fun _ row => pullback_rows_agree f.rows g.rows c.property row)

noncomputable def projection_certified (lift : LeftLeg cof g.carrier) :
    LeftLeg cof (projectionLeft covers f g).carrier :=
  LeftLeg.pullback lift f.carrier

variable {d : Objects} (p : (Sep).Hom d a) (q : (Sep).Hom d b)
  (square : (Sep).thenDo p f = (Sep).thenDo q g)

include square in
private theorem carrier_square : composeMap p.carrier f.carrier = composeMap q.carrier g.carrier :=
  congrArg (fun arrow : (Sep).Hom d c => arrow.carrier) square

noncomputable def lift : (Sep).Hom d (pullback covers f g) :=
  ⟨DiagramPullback.lift f.carrier g.carrier p.carrier q.carrier (carrier_square covers f g p q square),
    DemandInterpretation.Pullback.liftRows f.rows g.rows (Functional) p.rows q.rows (carrier_square covers f g p q square)⟩

theorem lift_left : (Sep).thenDo (lift covers f g p q square) (projectionLeft covers f g) = p := rfl

theorem lift_right : (Sep).thenDo (lift covers f g p q square) (projectionRight covers f g) = q := rfl

/-- The chosen carrier pullback is the strict model pullback
    when the common model has separated rows. -/
theorem lift_unique (other : (Sep).Hom d (pullback covers f g))
    (left : (Sep).thenDo other (projectionLeft covers f g) = p)
    (right : (Sep).thenDo other (projectionRight covers f g) = q) :
    other = lift covers f g p q square := by
  apply Strict.ext covers
  · exact DiagramPullback.lift_unique f.carrier g.carrier (square := carrier_square covers f g p q square) other.carrier
      (congrArg (fun arrow : (Sep).Hom d a => arrow.carrier) left)
      (congrArg (fun arrow : (Sep).Hom d b => arrow.carrier) right)
  · intro op entry
    exact row_ext covers f g
      (congrArg (fun arrow : (Sep).Hom d a => arrow.rows.row (op := op) entry) left)
      (congrArg (fun arrow : (Sep).Hom d b => arrow.rows.row (op := op) entry) right)

end Pullback

/-- A backward column retains the exact lifting certificate for its
    underlying strict arrow. -/
structure Certified (a b : Objects) where
  arrow : (Sep).Hom a b
  lifting : LeftLeg cof arrow.carrier

inductive Forward : Objects → Objects → Nat → Type (m+1) where
  | nil {a : Objects} : Forward a a 0
  | cons {a b c : Objects} {n : Nat} (head : (Sep).Hom a b) (tail : Forward b c n) : Forward a c (n+1)

namespace Forward

noncomputable def evaluate : {a b : Objects} → {n : Nat} → Forward covers a b n → (Sep).Hom a b
  | _, _, _, .nil => (Sep).id _
  | _, _, _, .cons head tail => (Sep).thenDo head (evaluate tail)

end Forward

structure Normalization (a c : Objects) (width : Nat) where
  carrier : Objects
  backward : Certified covers cof carrier a
  forward : Forward covers carrier c width

/-- Move a certified backward edge past the actual preceding finite
    forward chain, retaining every new certified left projection. -/
noncomputable def normalize :
    {a b c : Objects} → {n : Nat} → Forward covers a b n → Certified covers cof c b → Normalization covers cof a c n
  | _, _, c, _, .nil, last => ⟨c, last, .nil⟩
  | _, _, _, _, .cons first tail, last =>
    let earlier := normalize tail last
    let middle := pullback covers first earlier.backward.arrow
    ⟨middle, ⟨projectionLeft covers first earlier.backward.arrow,
        projection_certified covers cof first earlier.backward.arrow earlier.backward.lifting⟩,
      .cons (projectionRight covers first earlier.backward.arrow) earlier.forward⟩

theorem normalize_square {a b c : Objects} {n : Nat} (chain : Forward covers a b n) (last : Certified covers cof c b) :
    (Sep).thenDo (normalize covers cof chain last).backward.arrow (chain.evaluate covers) =
      (Sep).thenDo ((normalize covers cof chain last).forward.evaluate covers) last.arrow := by
  induction chain with
  | nil => rfl
  | cons first tail ih =>
    let earlier := normalize covers cof tail last
    exact (congrArg (fun map => (Sep).thenDo map (Forward.evaluate covers tail))
      (pullback_square covers first earlier.backward.arrow)).trans
      (congrArg ((Sep).thenDo (projectionRight covers first earlier.backward.arrow)) (ih last))

/-- A comparison of forward chains retains each intermediate vertical
    strict arrow as well as every adjacent strict row square. -/
inductive ForwardSquare :
    {a a' : Objects} → (Sep).Hom a a' →
    {b b' : Objects} → {width : Nat} → Forward covers a b width → Forward covers a' b' width →
      (Sep).Hom b b' → Type (m+1) where
  | nil {a a' : Objects} {start : (Sep).Hom a a'} : ForwardSquare start .nil .nil start
  | cons {a a' : Objects} {start : (Sep).Hom a a'}
      {v v' b b' : Objects} {n : Nat}
      {f : (Sep).Hom a v} {f' : (Sep).Hom a' v'}
      {tail : Forward covers v b n} {tail' : Forward covers v' b' n}
      {middle : (Sep).Hom v v'} {finish : (Sep).Hom b b'}
      (square : (Sep).thenDo f middle = (Sep).thenDo start f')
      (later : ForwardSquare middle tail tail' finish) :
      ForwardSquare start (.cons f tail) (.cons f' tail') finish

structure NormalizationMap {a a' c c' : Objects} {n : Nat}
    (start : (Sep).Hom a a') (finish : (Sep).Hom c c')
    (first : Normalization covers cof a c n) (next : Normalization covers cof a' c' n) where
  arrow : (Sep).Hom first.carrier next.carrier
  backward : (Sep).thenDo arrow next.backward.arrow = (Sep).thenDo first.backward.arrow start
  forwards : ForwardSquare covers arrow first.forward next.forward finish

section Changes

variable {a a' b b' c c' : Objects} {width : Nat}
  {start : (Sep).Hom a a'} {finish : (Sep).Hom b b'}
  {first : Forward covers a b width} {next : Forward covers a' b' width}

/-- A whole rectangular comparison slides to a comparison of the
    normalized paths, preserving the strict backward square and
    the entire family of adjacent forward squares. -/
noncomputable def normalizeMap (ladder : ForwardSquare covers start first next finish) :
    (left : Certified covers cof c b) → (right : Certified covers cof c' b') →
    (last : (Sep).Hom c c') →
    (Sep).thenDo last right.arrow = (Sep).thenDo left.arrow finish →
    NormalizationMap covers cof start last (normalize covers cof first left) (normalize covers cof next right) := by
  induction ladder with
  | nil =>
    intro left right last same
    exact ⟨last, same, .nil⟩
  | @cons a a' start v v' b b' n head head' tail tail' middle finish square later ih =>
    intro left right last same
    let normalized := normalize covers cof tail left
    let normalized' := normalize covers cof tail' right
    let tailMap := ih left right last same
    let toLeft := projectionLeft covers head normalized.backward.arrow
    let toRight := projectionRight covers head normalized.backward.arrow
    let ontoLeft := (Sep).thenDo toLeft start
    let ontoRight := (Sep).thenDo toRight tailMap.arrow
    have paired : (Sep).thenDo ontoLeft head' = (Sep).thenDo ontoRight normalized'.backward.arrow :=
      (congrArg ((Sep).thenDo toLeft) square.symm).trans
        ((congrArg (fun arrow => (Sep).thenDo arrow middle) (pullback_square covers head normalized.backward.arrow)).trans
          (congrArg ((Sep).thenDo toRight) tailMap.backward.symm))
    let compare := lift covers head' normalized'.backward.arrow ontoLeft ontoRight paired
    exact ⟨compare, lift_left covers head' normalized'.backward.arrow ontoLeft ontoRight paired,
      .cons (lift_right covers head' normalized'.backward.arrow ontoLeft ontoRight paired).symm tailMap.forwards⟩

end Changes

section Inverses

variable {E : SortCategory.{u,v}} {a b d : E.Obj} {f : E.Hom a b} {g : E.Hom b d}

private def composedInverse (inverseF : Inverse f) (inverseG : Inverse g) : Inverse (E.thenDo f g) where
  inv := E.thenDo inverseG.inv inverseF.inv
  forward_inv :=
    (E.assoc _ _ _).trans
      ((congrArg (E.thenDo f) (E.assoc _ _ _).symm).trans
        ((congrArg (fun arrow => E.thenDo f (E.thenDo arrow inverseF.inv)) inverseG.forward_inv).trans
          ((congrArg (E.thenDo f) (E.id_then _)).trans inverseF.forward_inv)))
  inv_forward :=
    (E.assoc _ _ _).trans
      ((congrArg (E.thenDo inverseG.inv) (E.assoc _ _ _).symm).trans
        ((congrArg (fun arrow => E.thenDo inverseG.inv (E.thenDo arrow g)) inverseF.inv_forward).trans
          ((congrArg (E.thenDo inverseG.inv) (E.id_then _)).trans inverseG.inv_forward)))

private def factorInverse {combined : E.Hom a d} (same : E.thenDo f g = combined)
    (inverseG : Inverse g) (inverseCombined : Inverse combined) : Inverse f where
  inv := E.thenDo g inverseCombined.inv
  forward_inv := (E.assoc _ _ _).symm.trans
    ((congrArg (fun arrow => E.thenDo arrow inverseCombined.inv) same).trans inverseCombined.forward_inv)
  inv_forward := by
    apply Inverse.cancel_right inverseG
    calc
      E.thenDo (E.thenDo (E.thenDo g inverseCombined.inv) f) g =
          E.thenDo (E.thenDo g inverseCombined.inv) (E.thenDo f g) := E.assoc _ _ _
      _ = E.thenDo (E.thenDo g inverseCombined.inv) combined :=
        congrArg (E.thenDo (E.thenDo g inverseCombined.inv)) same
      _ = E.thenDo g (E.thenDo inverseCombined.inv combined) := E.assoc _ _ _
      _ = E.thenDo g (E.id d) := congrArg (E.thenDo g) inverseCombined.inv_forward
      _ = g := E.then_id _
      _ = E.thenDo (E.id b) g := (E.id_then _).symm

end Inverses

set_option hygiene false in
local notation "Graph" => RoofLocalization.graph covers cof

/-- A strict map is saturated here if its graph is invertible in the
    verified ordinary roof localization. -/
abbrev Saturated {a b : Models} (arrow : Strict covers a b) : Prop :=
  Nonempty (Inverse ((Graph).map arrow))

theorem certified_saturated {a b : Models} (arrow : Strict covers a b)
    (certificate : LeftLeg cof arrow.carrier) : Saturated covers cof arrow :=
  ⟨RoofLocalization.graph_inverts covers cof arrow certificate⟩

theorem saturated_comp {a b d : Models} {f : Strict covers a b} {g : Strict covers b d}
    (first : Saturated covers cof f) (next : Saturated covers cof g) :
    Saturated covers cof (Strict.compose covers f g) := by
  obtain ⟨inverseF⟩ := first
  obtain ⟨inverseG⟩ := next
  exact ⟨(Graph).map_comp f g ▸ composedInverse inverseF inverseG⟩

theorem saturated_factor {a b d : Models} {f : Strict covers a b} {g : Strict covers b d} {h : Strict covers a d}
    (same : Strict.compose covers f g = h) (next : Saturated covers cof g) (both : Saturated covers cof h) :
    Saturated covers cof f := by
  obtain ⟨inverseG⟩ := next
  obtain ⟨inverseH⟩ := both
  exact ⟨factorInverse (((Graph).map_comp f g).symm.trans (congrArg (Graph).map same)) inverseG inverseH⟩

section RoofSaturation

variable {a b : Models}
  (first next : WholeRoof (sortEq := sortEq) covers cof a.rows b.rows)
  (refine' : Refinement covers first.2 next.2)

private def firstModel : Models := ⟨first.1.carrier, first.2.rows, first.2.full⟩

private def nextModel : Models := ⟨next.1.carrier, next.2.rows, next.2.full⟩

/-- Every actual strict refinement becomes invertible in the ordinary
    localization since both certified left legs commute strictly. -/
theorem refinement_saturated :
    Saturated covers cof (⟨refine'.value, refine'.carries⟩ :
      Strict covers (firstModel covers cof first) (nextModel covers cof next)) := by
  let direct : Strict covers (firstModel covers cof first) a := ⟨first.1.left, first.2.left⟩
  let later : Strict covers (nextModel covers cof next) a := ⟨next.1.left, next.2.left⟩
  let movement : Strict covers (firstModel covers cof first) (nextModel covers cof next) :=
    ⟨refine'.value, refine'.carries⟩
  have triangle : Strict.compose covers movement later = direct :=
    Strict.ext covers refine'.left refine'.leftRows
  exact saturated_factor covers cof triangle (certified_saturated covers cof later next.1.lifting)
    (certified_saturated covers cof direct first.1.lifting)

end RoofSaturation

section NormalizationSaturation

variable {a a' b b' c c' : Objects} {width : Nat}
  {start : (Sep).Hom a a'} {finish : (Sep).Hom b b'}
  {first : Forward covers a b width} {next : Forward covers a' b' width}
  (ladder : ForwardSquare covers start first next finish)
  (left : Certified covers cof c b) (right : Certified covers cof c' b')
  (last : (Sep).Hom c c') (same : (Sep).thenDo last right.arrow = (Sep).thenDo left.arrow finish)

/-- Backward normalization moves a saturated vertical comparison to
    a saturated comparison of the new pullback models. -/
theorem normalizeMap_saturated (weak : Saturated covers cof start) :
    Saturated covers cof (normalizeMap covers cof ladder left right last same).arrow := by
  let top := normalize covers cof first left
  let bottom := normalize covers cof next right
  exact saturated_factor covers cof (normalizeMap covers cof ladder left right last same).backward
    (certified_saturated covers cof bottom.backward.arrow bottom.backward.lifting)
    (saturated_comp covers cof (certified_saturated covers cof top.backward.arrow top.backward.lifting) weak)

end NormalizationSaturation

def ForwardSquare.allSaturated :
    {a a' b b' : Objects} → {n : Nat} → {start : (Sep).Hom a a'} → {finish : (Sep).Hom b b'} →
      {first : Forward covers a b n} → {next : Forward covers a' b' n} →
      ForwardSquare covers start first next finish → Prop
  | _, _, _, _, _, start, _, _, _, .nil => Saturated covers cof start
  | _, _, _, _, _, start, _, _, _, .cons _ tail =>
    Saturated covers cof start ∧ allSaturated tail

/-- If the input comparison has saturated verticals, every new
    vertical in the normalized rectangle is saturated as well. -/
theorem normalizeMap_all_saturated {a a' b b' c c' : Objects} {width : Nat}
    {start : (Sep).Hom a a'} {finish : (Sep).Hom b b'}
    {first : Forward covers a b width} {next : Forward covers a' b' width}
    (ladder : ForwardSquare covers start first next finish) :
    ∀ (left : Certified covers cof c b) (right : Certified covers cof c' b')
      (last : (Sep).Hom c c') (same : (Sep).thenDo last right.arrow = (Sep).thenDo left.arrow finish),
      ForwardSquare.allSaturated covers cof ladder → Saturated covers cof last →
      ForwardSquare.allSaturated covers cof (normalizeMap covers cof ladder left right last same).forwards := by
  induction ladder with
  | nil =>
    intro _ _ _ _ _ lastSat
    exact lastSat
  | @cons a a' start v v' b b' n head head' tail tail' middle finish square later ih =>
    intro left right last same weak lastSat
    exact ⟨normalizeMap_saturated covers cof (.cons square later) left right last same weak.1,
      ih left right last same weak.2 lastSat⟩

end NatCubical.Glue.Sections.PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels.BackwardNormalization
