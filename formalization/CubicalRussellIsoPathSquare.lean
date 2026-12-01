import CubicalRussellIsoPathReindex

namespace NatCubical.Glue.Sections

open BoundSides (CubeSub)

universe u

namespace FibrantIso

variable {base : Presheaf.{0}}
variable {A B C : Fibrant.{0,u} base}

theorem eq_of_forward {before after : FibrantIso A B} (forward : before.forward = after.forward) : before = after := by
  have back : before.backward = after.backward := by
    apply FamilyMap.equal_of_value_eq
    intro e target
    exact (congrArg before.backward.value.apply (after.forward_backward target).symm).trans
      ((congrArg (fun map => before.backward.value.apply (map.value.apply (after.backward.value.apply target))) forward.symm).trans
        (before.backward_forward (after.backward.value.apply target)))
  cases before
  cases after
  cases forward
  cases back
  rfl

private theorem second_heq {I : Type} {F : I → Type u}
    {before after : Sigma F} (same : before = after) : HEq before.2 after.2 := by
  subst after
  rfl

theorem onFibre_then_heq (first : FibrantIso A B) (next : FibrantIso B C)
    {e : Nat} (site : base.At e) (member : A.family.fibre site) :
    onFibre next.forward site (onFibre first.forward site member) = onFibre (first.thenIso next).forward site member := by
  have point : (⟨site, onFibre next.forward site (onFibre first.forward site member)⟩ : C.family.total.At e) =
      ⟨site, onFibre (first.thenIso next).forward site member⟩ :=
    (onFibre_total next.forward site _).trans
      ((congrArg next.forward.value.apply (onFibre_total first.forward site member)).trans
        (onFibre_total (first.thenIso next).forward site member).symm)
  exact eq_of_heq (second_heq point)

theorem reindex_member_heq (comparison : FibrantIso A B) {localContext : Presheaf.{0}} (change : Map localContext base)
    {e : Nat} (site : localContext.At e) (member : (A.reindex change).family.fibre site) :
    HEq ((comparison.reindex change).forward.value.apply ⟨site, member⟩).2
      (onFibre comparison.forward (change.apply site) member) :=
  (second_heq (comparison.reindex_forward_project change ⟨site, member⟩)).trans
    (second_heq (onFibre_total comparison.forward (change.apply site) member)).symm

def relabel {first next : Fibrant.{0,u} base}
    (sourceEq : A = first) (targetEq : B = next) (comparison : FibrantIso A B) : FibrantIso first next := by
  subst first next
  exact comparison

theorem relabel_heq {first next : Fibrant.{0,u} base}
    (sourceEq : A = first) (targetEq : B = next) (comparison : FibrantIso A B) :
    HEq (relabel sourceEq targetEq comparison) comparison := by
  subst first next
  rfl

/-- Named restriction is determined by its exact action on projected
    members, including any literal endpoint relabeling. -/
theorem reindex_eq_of_projects {localContext : Presheaf.{0}}
    {source target : Fibrant.{0,u} localContext}
    (comparison : FibrantIso A B) (change : Map localContext base)
    (atSource : A.reindex change = source) (atTarget : B.reindex change = target)
    (desired : FibrantIso source target)
    (agrees : ∀ {e : Nat} (value : source.family.total.At e),
      comparison.forward.value.apply ((A.family.realizedMap change (congrArg Fibrant.family atSource)).value.apply value) =
        (B.family.realizedMap change (congrArg Fibrant.family atTarget)).value.apply (desired.forward.value.apply value)) :
    relabel atSource atTarget (comparison.reindex change) = desired := by
  subst source target
  apply FibrantIso.eq_of_forward
  apply FamilyMap.equal_of_value_eq
  intro e value
  apply (B.family.reindexLift change).ext
  · exact ((comparison.reindex change).forward.over value).trans (desired.forward.over value).symm
  · exact (comparison.reindex_forward_project change value).trans (agrees value)

end FibrantIso

namespace Russell.IsoPath

variable {d : Nat} {A B C : RussellCode.{u} d}
variable (first : FibrantIso A B) (next : FibrantIso B C)

private theorem cast_heq {A B : Type u} (same : A = B) (value : A) : HEq (cast same value) value := by
  subst B
  rfl

private theorem second_heq {I : Type} {F : I → Type u}
    {before after : Sigma F} (same : before = after) : HEq before.2 after.2 := by
  subst after
  rfl

private def promoted : FamilyMap.Presentation (uaBase C).family.projection (code first).family.projection where
  encode := (presentation first).encode.thenFamily (next.reindex (uaExterior d)).forward
  decode := (next.reindex (uaExterior d)).backward.thenFamily (presentation first).decode
  encode_decode member :=
    (congrArg (next.reindex (uaExterior d)).forward.value.apply
      ((presentation first).encode_decode ((next.reindex (uaExterior d)).backward.value.apply member))).trans
        ((next.reindex (uaExterior d)).forward_backward member)
  decode_encode member :=
    (congrArg (presentation first).decode.value.apply
      ((next.reindex (uaExterior d)).backward_forward ((presentation first).encode.value.apply member))).trans
        ((presentation first).decode_encode member)

private theorem promoted_kan : (promoted first next).kan (uaBase C).kan = (code first).kan := by
  apply FamilyMap.Presentation.kan_exact
  exact FamilyMap.Preserves.thenFamily ((presentation first).encode_preserves (uaBase B).kan)
    ((next.reindex (uaExterior d)).forward_preserves)

/-- Retype the interpolated code through constant C. Its A branch is
    unchanged, and its B branch is acted upon by the second iso. -/
def step : FibrantIso (code first) (code (first.thenIso next)) := by
  let chosen := FibrantIso.ofPresentations (promoted first next) (presentation (first.thenIso next)) (uaBase C).kan
  have kan := promoted_kan first next
  refine ⟨chosen.forward, chosen.backward, chosen.backward_forward, chosen.forward_backward, ?_, ?_⟩
  · intro e box legal
    exact (congrArg (fun k => chosen.forward.value.apply (k.compose box legal)) kan).symm.trans
      (chosen.forward_preserves box legal)
  · intro e box legal
    exact (chosen.backward_preserves box legal).trans
      (congrArg (fun k => k.compose (chosen.backward.mapBox box) legal) kan)

theorem step_raw_match {e : Nat} {before : (code first).family.total.At e}
    {after : (code (first.thenIso next)).family.total.At e}
    (raw : (promoted first next).encode.value.apply before = (presentation (first.thenIso next)).encode.value.apply after) :
    (step first next).forward.value.apply before = after :=
  FibrantIso.ofPresentations_forward_matches (promoted first next) (presentation (first.thenIso next)) (uaBase C).kan raw

theorem step_on_zero {e : Nat} (site : (representable (d+1)).At e) (zero : zeroAt site = true)
    (before : (code first).family.fibre site) (after : (code (first.thenIso next)).family.fibre site)
    (same : HEq before after) :
    (step first next).forward.value.apply ⟨site, before⟩ = ⟨site, after⟩ := by
  apply step_raw_match
  let m := (uaExterior d).apply site
  let firstValue := cast (fibre_if_true (A := A) (B := B) site zero) before
  let nextValue := cast (fibre_if_true (A := A) (B := C) site zero) after
  have agrees : firstValue = nextValue := eq_of_heq
    ((cast_heq _ before).trans (same.trans (cast_heq _ after).symm))
  have left := encode_true first site zero before
  have right := encode_true (first.thenIso next) site zero after
  refine Sigma.ext ?_ ?_
  · exact ((next.reindex (uaExterior d)).forward.over ⟨site, encodeAt first site before⟩)
  · exact ((next.reindex_member_heq (uaExterior d) site (encodeAt first site before)).trans
      (heq_of_eq ((congrArg (FibrantIso.onFibre next.forward m) left).trans
        ((FibrantIso.onFibre_then_heq first next m firstValue).trans
          ((congrArg (FibrantIso.onFibre (first.thenIso next).forward m) agrees).trans right.symm)))))

/-- The actual composition square of code lines. -/
def compositionSquare : RussellCode.{u} ((d+1)+1) := code (step first next)

theorem compositionSquare_bottom :
    russellUniverse.restrict (compositionSquare first next) (CubeSub.close false) = code first :=
  code_endpoint (step first next) false

theorem compositionSquare_top :
    russellUniverse.restrict (compositionSquare first next) (CubeSub.close true) = code (first.thenIso next) :=
  code_endpoint (step first next) true

private theorem zero_on_closed {e : Nat} (member : (representable d).At e) :
    zeroAt ((cubeMap (CubeSub.close false)).apply member) = true := by
  induction member using Quot.ind with
  | mk further => rfl

theorem compositionSquare_left :
    russellUniverse.restrict (compositionSquare first next) ((CubeSub.close false : CubeSub (d+1) d).lift) =
      A.reindex (uaExterior d) := by
  let corner : CubeSub (d+1) d := CubeSub.close false
  have equal := (code_endpoint first false).trans (code_endpoint (first.thenIso next) false).symm
  refine (code_relative (step first next) corner equal ?_).trans ?_
  · intro e site name compares before after members
    exact step_on_zero first next site ((congrArg zeroAt compares).symm.trans (zero_on_closed name)) before after members
  · exact congrArg (fun type : RussellCode.{u} d => type.reindex (uaExterior d)) (code_endpoint (first.thenIso next) false)

private theorem drop_right (d : Nat) :
    (cubeMap (CubeSub.close true : CubeSub (d+1) d)).thenMap (uaExterior d) = Map.identityMap (representable d) :=
  (cubeMap_compose CubeSub.weaken (CubeSub.close true)).symm.trans
    ((congrArg cubeMap (weaken_close d true)).trans (cubeMap_identity d))

private theorem rawRightEq (X : RussellCode.{u} d) :
    (uaBase X).reindex (cubeMap (CubeSub.close true)) = X :=
  (X.reindex_compose (uaExterior d) (cubeMap (CubeSub.close true))).trans
    ((congrArg X.reindex (drop_right d)).trans X.reindex_identity)

private def rawRight (X : RussellCode.{u} d) :
    FamilyMap X.family.projection (uaBase X).family.projection (cubeMap (CubeSub.close true)) :=
  (uaBase X).family.realizedMap (cubeMap (CubeSub.close true)) (congrArg Fibrant.family (rawRightEq X))

private theorem rawRight_project (X : RussellCode.{u} d) {e : Nat} (value : X.family.total.At e) :
    (X.family.reindexFamilyMap (uaExterior d)).value.apply ((rawRight X).value.apply value) = value :=
  Sigma.ext (((congrArg (uaExterior d).apply ((rawRight X).over value))).trans
    (congrArg (fun map => map.apply value.1) (drop_right d)))
    ((uaBase X).family.realizedMap_value (cubeMap (CubeSub.close true)) (congrArg Fibrant.family (rawRightEq X)) value)

private def displayRight {X Y : RussellCode.{u} d} (comparison : FibrantIso X Y) :
    FamilyMap Y.family.projection (code comparison).family.projection (cubeMap (CubeSub.close true)) :=
  (code comparison).family.realizedMap (cubeMap (CubeSub.close true)) (congrArg Fibrant.family (code_endpoint comparison true))

private theorem past_zero {e : Nat} (name : (representable d).At e) :
    zeroAt ((cubeMap (CubeSub.close true)).apply name) = false := by
  induction name using Quot.ind with
  | mk sub => rfl

private theorem encode_displayRight {X Y : RussellCode.{u} d} (comparison : FibrantIso X Y) {e : Nat} (value : Y.family.total.At e) :
    (presentation comparison).encode.value.apply ((displayRight comparison).value.apply value) =
      (rawRight Y).value.apply value := by
  let shown := (displayRight comparison).value.apply value
  let named := (displayRight comparison).over value
  have inactive : zeroAt shown.1 ≠ true :=
    fun hit => Bool.noConfusion (((congrArg zeroAt named).trans (past_zero value.1)).symm.trans hit)
  refine Sigma.ext (named.trans ((rawRight Y).over value).symm) ?_
  exact (heq_of_eq (encode_false comparison shown.1 inactive shown.2)).trans
    ((cast_heq _ shown.2).trans
      (((code comparison).family.realizedMap_value _ _ value).trans
        ((uaBase Y).family.realizedMap_value _ (congrArg Fibrant.family (rawRightEq Y)) value).symm))

private theorem rawRight_forward {e : Nat} (value : B.family.total.At e) :
    ((next.reindex (uaExterior d)).forward.value.apply ((rawRight B).value.apply value)) =
      (rawRight C).value.apply (next.forward.value.apply value) := by
  let projected := (rawRight B).value.apply value
  let output := (next.reindex (uaExterior d)).forward.value.apply projected
  apply (C.family.reindexLift (uaExterior d)).ext
  · exact ((next.reindex (uaExterior d)).forward.over projected).trans
      (((rawRight B).over value).trans
        ((congrArg (cubeMap (CubeSub.close true)).apply (next.forward.over value).symm).trans
          ((rawRight C).over (next.forward.value.apply value)).symm))
  · exact (next.reindex_forward_project (uaExterior d) projected).trans
      ((congrArg next.forward.value.apply (rawRight_project B value)).trans (rawRight_project C (next.forward.value.apply value)).symm)

theorem step_right {e : Nat} (value : B.family.total.At e) :
    (step first next).forward.value.apply ((displayRight first).value.apply value) =
      (displayRight (first.thenIso next)).value.apply (next.forward.value.apply value) := by
  apply step_raw_match
  exact (congrArg (next.reindex (uaExterior d)).forward.value.apply (encode_displayRight first value)).trans
    ((rawRight_forward next value).trans (encode_displayRight (first.thenIso next) (next.forward.value.apply value)).symm)

private theorem isoCode_of_heq {P Q P' Q' : RussellCode.{u} d} (sources : P = P') (targets : Q = Q')
    {before : FibrantIso P Q} {after : FibrantIso P' Q'} (same : HEq before after) :
    code before = code after := by
  subst P' Q'
  cases same
  rfl

theorem compositionSquare_right :
    russellUniverse.restrict (compositionSquare first next) ((CubeSub.close true : CubeSub (d+1) d).lift) =
      code next := by
  let cut : CubeSub (d+1) d := CubeSub.close true
  let sameSource := code_endpoint first true
  let sameTarget := code_endpoint (first.thenIso next) true
  let restricted := (step first next).reindex (cubeMap cut)
  have equal := FibrantIso.reindex_eq_of_projects (step first next) (cubeMap cut) sameSource sameTarget
    next (step_right first next)
  have comparison : HEq restricted next := (FibrantIso.relabel_heq sameSource sameTarget restricted).symm.trans
    (heq_of_eq equal)
  exact (code_pull (step first next) cut).trans (isoCode_of_heq sameSource sameTarget comparison)


/-- An iso acts by literal identification on the entire named face. -/
def FixedOn {X Y : RussellCode.{u} d} {e : Nat} (comparison : FibrantIso X Y) (name : CubeSub d e) : Prop :=
  ∀ {f : Nat} (site : (representable d).At f) (localSite : (representable e).At f),
    (cubeMap name).apply localSite = site →
    ∀ (before : X.family.fibre site) (after : Y.family.fibre site),
      HEq before after → comparison.forward.value.apply ⟨site, before⟩ = ⟨site, after⟩

theorem fixed_then {e : Nat} (name : CubeSub d e)
    (codes : russellUniverse.restrict A name = russellUniverse.restrict B name)
    (firstFixed : FixedOn first name) (nextFixed : FixedOn next name) : FixedOn (first.thenIso next) name := by
  intro f site localSite named before after same
  have localTypes : A.family.fibre ((cubeMap name).apply localSite) = B.family.fibre ((cubeMap name).apply localSite) :=
    congrArg (fun (type : RussellCode.{u} e) => type.family.fibre localSite) codes
  have types : A.family.fibre site = B.family.fibre site :=
    (congrArg A.family.fibre named.symm).trans (localTypes.trans (congrArg B.family.fibre named))
  let intermediate := cast types before
  exact (congrArg next.forward.value.apply (firstFixed site localSite named before intermediate (cast_heq _ _).symm)).trans
    (nextFixed site localSite named intermediate after ((cast_heq _ _).trans same))

theorem step_fixed {e : Nat} (name : CubeSub d e) (nextFixed : FixedOn next name) :
    FixedOn (step first next) name.lift := by
  intro f site localSite named before after same
  by_cases zero : zeroAt site = true
  · exact step_on_zero first next site zero before after same
  · apply step_raw_match
    let m := (uaExterior d).apply site
    let localName := (uaExterior e).apply localSite
    let firstMember := cast (fibre_if_false (A := A) (B := B) site zero) before
    let nextMember := cast (fibre_if_false (A := A) (B := C) site zero) after
    have align : (cubeMap name).apply localName = m :=
      (congrArg (fun map => map.apply localSite) (UaReindex.drop_square name)).symm.trans (congrArg (uaExterior d).apply named)
    have matchingMembers : HEq firstMember nextMember := (cast_heq _ _).trans (same.trans (cast_heq _ _).symm)
    have literal : FibrantIso.onFibre next.forward m firstMember = nextMember :=
      eq_of_heq ((second_heq (FibrantIso.onFibre_total next.forward m firstMember)).trans
        (second_heq (nextFixed m localName align firstMember nextMember matchingMembers)))
    refine Sigma.ext ?_ ?_
    · exact ((next.reindex (uaExterior d)).forward.over ⟨site, encodeAt first site before⟩)
    · exact (next.reindex_member_heq (uaExterior d) site (encodeAt first site before)).trans
        (heq_of_eq ((congrArg (FibrantIso.onFibre next.forward m) (encode_false first site zero before)).trans
          (literal.trans (encode_false (first.thenIso next) site zero after).symm)))

/-- If both isomorphisms fix a common named face, the whole composition
    square is literally constant on that face. -/
theorem compositionSquare_relative {e : Nat} (name : CubeSub d e)
    (ab : russellUniverse.restrict A name = russellUniverse.restrict B name)
    (bc : russellUniverse.restrict B name = russellUniverse.restrict C name)
    (firstFixed : FixedOn first name) (nextFixed : FixedOn next name) :
    russellUniverse.restrict (compositionSquare first next) name.lift.lift =
      ((russellUniverse.restrict C name).reindex (uaExterior e)).reindex (uaExterior (e+1)) := by
  have low := code_relative first name ab firstFixed
  have high := code_relative (first.thenIso next) name (ab.trans bc) (fixed_then first next name ab firstFixed nextFixed)
  have sides := low.trans ((congrArg (fun type : RussellCode.{u} e => type.reindex (uaExterior e)) bc).trans high.symm)
  exact (code_relative (step first next) name.lift sides (step_fixed first next name nextFixed)).trans
    (congrArg (fun type => type.reindex (uaExterior (e+1))) high)


end Russell.IsoPath

end NatCubical.Glue.Sections
