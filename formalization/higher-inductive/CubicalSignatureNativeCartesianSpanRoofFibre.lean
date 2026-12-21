import CubicalSignatureNativeCartesianLineRoofFibre

namespace NatCubical.Glue.Sections.SignatureNativeCartesianSpanRoofFibre

open SignatureIdentityCompiler (Context)
open SignatureNativeMixedPrefixes (Prefix)
open SignatureNativePrefixExpressions (Shape)
open SignatureNativePrefixCodeLineModels (Endpoint)
open SignatureNativeEndpointSpanReedyFunctor (ReedySpan)
open SignatureNativeVaryingReedySpans (JointSpan includeFixed)
open SignatureNativeVaryingSignedSpanCategory (Marked)
open SignatureNativeVaryingSpanCartesianFactor (factor_unique)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels
open OperationalHypercovers (Cocycle)
open RoofLocalization (Functor)

universe u

noncomputable section

variable {B : Context.{u}} {P : Prefix B} {S : Shape P.paths} {ends : Bool → Endpoint S}
  {W : P.models.Obj}

abbrev fixedEnds (side : Bool) := (ends side).family W

private abbrev models := SignatureNativeVaryingReedySpans.category ends
private abbrev put := (includeFixed ends W).obj
private abbrev reedy := ReedySpan (fixedEnds (ends := ends) (W := W))

/-- The vertical maps are the original varying span maps constrained
    to lie over the prescribed earlier identity. -/
def vertical (ends : Bool → Endpoint S) (W : P.models.Obj) : PrincipalMatching.SortCategory.{u+1,u+1} where
  Obj := ReedySpan (fixedEnds (ends := ends) (W := W))
  Hom A B := {f : (models (ends := ends)).Hom (put (ends := ends) (W := W) A) (put (ends := ends) (W := W) B) //
    f.middle.old = P.models.id W}
  id A := ⟨(models (ends := ends)).id (put (ends := ends) (W := W) A), rfl⟩
  thenDo f g := ⟨(models (ends := ends)).thenDo f.val g.val,
    (congrArg (fun first => P.models.thenDo first g.val.middle.old) f.property).trans
      ((congrArg (P.models.thenDo (P.models.id W)) g.property).trans (P.models.id_then _))⟩
  id_then f := Subtype.ext ((models (ends := ends)).id_then f.val)
  then_id f := Subtype.ext ((models (ends := ends)).then_id f.val)
  assoc f g h := Subtype.ext ((models (ends := ends)).assoc f.val g.val h.val)

variable {X Y : JointSpan ends} {leftModel rightModel : reedy (ends := ends) (W := W)}
  (left : (models (ends := ends)).Hom (put leftModel) X)
  (right : (models (ends := ends)).Hom (put rightModel) Y)

private abbrev v := vertical ends W

variable (mark : Marked ends left)

variable (leftLift : left.middle.value.Lift) (rightLift : right.middle.value.Lift)
  (leftEnds : ∀ side, ((ends side).change left.middle.old).Lift)
  (rightEnds : ∀ side, ((ends side).change right.middle.old).Lift)

private abbrev factor {Z : JointSpan ends} {A Q : reedy (ends := ends) (W := W)}
    (h : (models (ends := ends)).Hom (put Q) Z) (lift : h.middle.value.Lift)
    (endsLift : ∀ side, ((ends side).change h.middle.old).Lift)
    (g : (models (ends := ends)).Hom (put A) Z)
    (over : g.middle.old = P.models.thenDo (P.models.id W) h.middle.old) :=
  SignatureNativeVaryingSpanCartesianFactor.factor h lift endsLift g (P.models.id W) over

private theorem factor_commutes {Z : JointSpan ends} {A Q : reedy (ends := ends) (W := W)}
    (h : (models (ends := ends)).Hom (put Q) Z) (lift : h.middle.value.Lift)
    (endsLift : ∀ side, ((ends side).change h.middle.old).Lift)
    (g : (models (ends := ends)).Hom (put A) Z)
    (over : g.middle.old = P.models.thenDo (P.models.id W) h.middle.old) :
    (models (ends := ends)).thenDo (factor h lift endsLift g over) h = g :=
  SignatureNativeVaryingSpanCartesianFactor.factor_commutes h lift endsLift g _ over

/-- Roofs in the actual varying span category over the two prescribed
    earlier roof legs, retaining the fixed earlier model of the apex. -/
structure Roof where
  apex : reedy (ends := ends) (W := W)
  incoming : (models (ends := ends)).Hom (put apex) X
  outgoing : (models (ends := ends)).Hom (put apex) Y
  incoming_old : incoming.middle.old = left.middle.old
  outgoing_old : outgoing.middle.old = right.middle.old
  incoming_mark : Marked ends incoming

variable {left right}

structure Move (first next : Roof left right) where
  value : (v (ends := ends) (W := W)).Hom first.apex next.apex
  left : (models (ends := ends)).thenDo value.val next.incoming = first.incoming
  right : (models (ends := ends)).thenDo value.val next.outgoing = first.outgoing

theorem Move.ext {first next : Roof left right} {one later : Move first next}
    (same : one.value = later.value) : one = later := by
  cases one
  cases later
  cases same
  rfl

/-- Refinements retain both actual roof triangles and the identity of
    the specified earlier apex. -/
def category : PrincipalMatching.SortCategory.{u+1,u+1} where
  Obj := Roof left right
  Hom := Move
  id roof := ⟨(v (ends := ends) (W := W)).id roof.apex,
    (models (ends := ends)).id_then _, (models (ends := ends)).id_then _⟩
  thenDo first next := ⟨(v (ends := ends) (W := W)).thenDo first.value next.value,
    ((models (ends := ends)).assoc _ _ _).trans
      ((congrArg ((models (ends := ends)).thenDo first.value.val) next.left).trans first.left),
    ((models (ends := ends)).assoc _ _ _).trans
      ((congrArg ((models (ends := ends)).thenDo first.value.val) next.right).trans first.right)⟩
  id_then f := Move.ext ((v (ends := ends) (W := W)).id_then f.value)
  then_id f := Move.ext ((v (ends := ends) (W := W)).then_id f.value)
  assoc f g h := Move.ext ((v (ends := ends) (W := W)).assoc f.value g.value h.value)

variable (left right)

private abbrev verticalMark {A D : (v (ends := ends) (W := W)).Obj}
    (f : (v (ends := ends) (W := W)).Hom A D) := Marked ends f.val

abbrev fixedRoofs (_left : (models (ends := ends)).Hom (put leftModel) X) (_right : (models (ends := ends)).Hom (put rightModel) Y) :=
  Cocycle.category (D := vertical (ends := ends) (W := W)) verticalMark leftModel rightModel

private def fixed (roof : Roof left right) : (fixedRoofs left right).Obj where
  apex := roof.apex
  left := ⟨factor left leftLift leftEnds roof.incoming
    (roof.incoming_old.trans (P.models.id_then left.middle.old).symm), rfl⟩
  right := ⟨factor right rightLift rightEnds roof.outgoing
    (roof.outgoing_old.trans (P.models.id_then right.middle.old).symm), rfl⟩
  cover := SignatureNativeVaryingSpanCartesianFactor.factor_marked left leftLift leftEnds roof.incoming
    (P.models.id W) (roof.incoming_old.trans (P.models.id_then left.middle.old).symm) roof.incoming_mark (P.identityMarked W)

private theorem fixed_left (roof : Roof left right) :
    (models (ends := ends)).thenDo (fixed left right leftLift rightLift leftEnds rightEnds roof).left.val left = roof.incoming :=
  factor_commutes left leftLift leftEnds _ _

private theorem fixed_right (roof : Roof left right) :
    (models (ends := ends)).thenDo (fixed left right leftLift rightLift leftEnds rightEnds roof).right.val right = roof.outgoing :=
  factor_commutes right rightLift rightEnds _ _

/-- Factoring both original legs acts on the entire strict fibre over
    the prescribed earlier roof. The apex and every vertical refinement
    are preserved exactly. -/
def factorRoofs : Functor (category (left := left) (right := right)) (fixedRoofs left right) where
  obj := fixed left right leftLift rightLift leftEnds rightEnds
  map {A D} move := {
    value := move.value
    left := Subtype.ext (SignatureNativeVaryingSpanCartesianFactor.factor_unique left leftLift leftEnds A.incoming (P.models.id W)
      (A.incoming_old.trans (P.models.id_then left.middle.old).symm) _
      ((congrArg (fun prior => P.models.thenDo prior (P.models.id W)) move.value.property).trans (P.models.id_then _))
      (((models (ends := ends)).assoc _ _ _).trans
        ((congrArg ((models (ends := ends)).thenDo move.value.val) (fixed_left left right leftLift rightLift leftEnds rightEnds D)).trans move.left)))
    right := Subtype.ext (SignatureNativeVaryingSpanCartesianFactor.factor_unique right rightLift rightEnds A.outgoing (P.models.id W)
      (A.outgoing_old.trans (P.models.id_then right.middle.old).symm) _
      ((congrArg (fun prior => P.models.thenDo prior (P.models.id W)) move.value.property).trans (P.models.id_then _))
      (((models (ends := ends)).assoc _ _ _).trans
        ((congrArg ((models (ends := ends)).thenDo move.value.val) (fixed_right left right leftLift rightLift leftEnds rightEnds D)).trans move.right))) }
  map_id _ := Cocycle.Refinement.ext verticalMark rfl
  map_comp _ _ := Cocycle.Refinement.ext verticalMark rfl

private def original (roof : (fixedRoofs left right).Obj) : Roof left right where
  apex := roof.apex
  incoming := (models (ends := ends)).thenDo roof.left.val left
  outgoing := (models (ends := ends)).thenDo roof.right.val right
  incoming_old := (congrArg (fun f => P.models.thenDo f left.middle.old) roof.left.property).trans (P.models.id_then left.middle.old)
  outgoing_old := (congrArg (fun f => P.models.thenDo f right.middle.old) roof.right.property).trans (P.models.id_then right.middle.old)
  incoming_mark := (P.adjoinUniverse S).composeMarked roof.cover mark

/-- Reattach the two genuine Cartesian projection arrows to each
    fixed-fibre roof, with its original marked incoming leg. -/
def glueRoofs : Functor (fixedRoofs left right) (category (left := left) (right := right)) where
  obj := original left right mark
  map move := {
    value := move.value
    left := ((models (ends := ends)).assoc _ _ _).symm.trans
      (congrArg (fun f => (models (ends := ends)).thenDo f.val left) move.left)
    right := ((models (ends := ends)).assoc _ _ _).symm.trans
      (congrArg (fun f => (models (ends := ends)).thenDo f.val right) move.right) }
  map_id _ := Move.ext rfl
  map_comp _ _ := Move.ext rfl

private theorem roof_ext {A D : Roof left right} (apex : A.apex = D.apex)
    (first : HEq A.incoming D.incoming) (next : HEq A.outgoing D.outgoing) : A = D := by
  cases A
  cases D
  cases apex
  cases first
  cases next
  rfl

private theorem fixed_ext {A D : (fixedRoofs left right).Obj} (apex : A.apex = D.apex)
    (first : HEq A.left D.left) (next : HEq A.right D.right) : A = D := by
  cases A
  cases D
  cases apex
  cases first
  cases next
  rfl

private theorem original_fixed (roof : Roof left right) :
    original left right mark (fixed left right leftLift rightLift leftEnds rightEnds roof) = roof :=
  roof_ext left right rfl (heq_of_eq (fixed_left left right leftLift rightLift leftEnds rightEnds roof))
    (heq_of_eq (fixed_right left right leftLift rightLift leftEnds rightEnds roof))

private theorem fixed_original (roof : (fixedRoofs left right).Obj) :
    fixed left right leftLift rightLift leftEnds rightEnds (original left right mark roof) = roof := by
  let first := fixed left right leftLift rightLift leftEnds rightEnds (original left right mark roof)
  have leftEq : first.left = roof.left :=
    Subtype.ext ((SignatureNativeVaryingSpanCartesianFactor.factor_unique left leftLift leftEnds ((models (ends := ends)).thenDo roof.left.val left)
      (P.models.id W) (((congrArg (fun a => P.models.thenDo a left.middle.old) roof.left.property).trans
        (P.models.id_then left.middle.old)).trans (P.models.id_then left.middle.old).symm) roof.left.val roof.left.property rfl).symm)
  have rightEq : first.right = roof.right :=
    Subtype.ext ((SignatureNativeVaryingSpanCartesianFactor.factor_unique right rightLift rightEnds ((models (ends := ends)).thenDo roof.right.val right)
      (P.models.id W) (((congrArg (fun a => P.models.thenDo a right.middle.old) roof.right.property).trans
        (P.models.id_then right.middle.old)).trans (P.models.id_then right.middle.old).symm) roof.right.val roof.right.property rfl).symm)
  exact fixed_ext left right rfl (heq_of_eq leftEq) (heq_of_eq rightEq)

private theorem Move.heq_ext {A D A' D' : Roof left right} {first : Move A D} {next : Move A' D'}
    (sameA : A = A') (sameD : D = D') (same : HEq first.value next.value) : HEq first next := by
  cases sameA
  cases sameD
  exact heq_of_eq (Move.ext (eq_of_heq same))

private theorem fixed_heq {A D A' D' : (fixedRoofs left right).Obj}
    {first : (fixedRoofs left right).Hom A D}
    {next : (fixedRoofs left right).Hom A' D'}
    (sameA : A = A') (sameD : D = D') (same : HEq first.value next.value) : HEq first next := by
  cases sameA
  cases sameD
  exact heq_of_eq (Cocycle.Refinement.ext verticalMark (eq_of_heq same))

/-- Both descriptions retain every strict refinement, including all
    strings of composable refinements in the original nerve. -/
theorem factor_glue :
    (factorRoofs left right leftLift rightLift leftEnds rightEnds).comp (glueRoofs left right mark) =
      RoofNerves.Nerve.identity _ :=
  Functor.ext_pointwise (original_fixed left right mark leftLift rightLift leftEnds rightEnds) fun {_ _} _ =>
    Move.heq_ext left right (original_fixed left right mark leftLift rightLift leftEnds rightEnds _)
      (original_fixed left right mark leftLift rightLift leftEnds rightEnds _) HEq.rfl

theorem glue_factor :
    (glueRoofs left right mark).comp (factorRoofs left right leftLift rightLift leftEnds rightEnds) =
      RoofNerves.Nerve.identity _ :=
  Functor.ext_pointwise (fixed_original left right mark leftLift rightLift leftEnds rightEnds) fun {_ _} _ =>
    fixed_heq left right (fixed_original left right mark leftLift rightLift leftEnds rightEnds _)
      (fixed_original left right mark leftLift rightLift leftEnds rightEnds _) HEq.rfl

end
end NatCubical.Glue.Sections.SignatureNativeCartesianSpanRoofFibre
