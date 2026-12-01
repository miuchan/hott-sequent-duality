import CubicalDisplayedGlue
import CubicalPresheafPathKan
import CubicalRussellUniverseKan

namespace NatCubical.Glue.Sections.Russell

open BoundSides (CubeSub Dimension)

universe u

abbrev uaExtent (d : Nat) : Extent (d+1) :=
  (Extent.newest d false).union (Extent.newest d true)

abbrev uaContext (d : Nat) := (uaExtent d).asFace.context

def uaTest (d : Nat) : (uaExtent d).asFace.Test :=
  (uaExtent d).faceTest (fun sub => @instDecidableOr _ _
    (Extent.newestDecidable false sub) (Extent.newestDecidable true sub))

def uaExterior (d : Nat) : Map (representable (d+1)) (representable d) :=
  cubeMap CubeSub.weaken

def uaPartExterior (d : Nat) : Map (uaContext d) (representable d) :=
  (uaExtent d).includeFace.thenMap (uaExterior d)

def uaEndpointMap (d : Nat) (side : Bool) : Map (representable d) (uaContext d) where
  apply name := ⟨(cubeMap (CubeSub.close side)).apply name, by
    induction name using Quot.ind with
    | mk sub =>
      have endpoint := (Extent.newest d side).stable (Extent.newest_close_active d side) sub
      cases side
      · exact Or.inl endpoint
      · exact Or.inr endpoint⟩
  natural name sub := Subtype.ext ((cubeMap (CubeSub.close side)).natural name sub)

theorem uaEndpoint_include (d : Nat) (side : Bool) :
    (uaEndpointMap d side).thenMap (uaExtent d).includeFace = cubeMap (CubeSub.close side) :=
  Map.equal_of_apply_eq (fun _ => rfl)

theorem uaEndpoint_exterior (d : Nat) (side : Bool) :
    (uaEndpointMap d side).thenMap (uaPartExterior d) = Map.identityMap (representable d) := by
  change ((uaEndpointMap d side).thenMap (uaExtent d).includeFace).thenMap (uaExterior d) = _
  rw [uaEndpoint_include]
  exact (cubeMap_compose (CubeSub.weaken : CubeSub d (d+1)) (CubeSub.close side)).symm.trans
    ((congrArg cubeMap (weaken_close d side)).trans (cubeMap_identity d))

private def leftTest (d : Nat) : (Extent.newest d false).asFace.Test :=
  (Extent.newest d false).faceTest (fun sub => Extent.newestDecidable false sub)

private def leftChoice (parameter : (uaContext d).At e) : Bool :=
  (leftTest d).exposed parameter.val

private theorem uaCoverage (parameter : (uaContext d).At e) :
    (Extent.newest d false).asFace.holds parameter.val ∨ (Extent.newest d true).asFace.holds parameter.val := by
  rcases parameter with ⟨name, active⟩
  induction name using Quot.ind with
  | mk sub => exact active

private theorem uaDisjoint (parameter : (representable (d+1)).At e)
    (left : (Extent.newest d false).asFace.holds parameter)
    (right : (Extent.newest d true).asFace.holds parameter) : False := by
  induction parameter using Quot.ind with
  | mk sub => exact Extent.newest_disjoint sub left right

private theorem eq_false_unless_true {value : Bool} (excluded : value ≠ true) : value = false := by
  cases value
  · rfl
  · exact (excluded rfl).elim

private theorem leftChoice_natural (parameter : (uaContext d).At e) (sub : CubeSub e f) :
    leftChoice ((uaContext d).restrict parameter sub) = leftChoice parameter := by
  rcases uaCoverage parameter with left | right
  · exact (((leftTest d).exposed_iff _).mpr ((Extent.newest d false).asFace.stable left sub)).trans
      (((leftTest d).exposed_iff _).mpr left).symm
  · have now := (Extent.newest d true).asFace.stable right sub
    exact (eq_false_unless_true (fun claimed =>
      uaDisjoint _ (((leftTest d).exposed_iff _).mp claimed) now)).trans
      ((eq_false_unless_true (fun claimed => uaDisjoint _
        (((leftTest d).exposed_iff _).mp claimed) right)).symm)

private theorem endpointChoice (side : Bool) (name : (representable d).At e) :
    leftChoice ((uaEndpointMap d side).apply name) = !side := by
  induction name using Quot.ind with
  | mk sub =>
    have endpoint := (Extent.newest d side).stable (Extent.newest_close_active d side) sub
    cases side
    · exact ((leftTest d).exposed_iff _).mpr endpoint
    · exact eq_false_unless_true (fun claimed => uaDisjoint _
        (((leftTest d).exposed_iff _).mp claimed) endpoint)

/-- A natural code system with A on the zero face and B on the one face. -/
def uaPartCodes (A B : RussellCode.{u} d) : Map (uaContext d) russellUniverse.{u} where
  apply parameter := if leftChoice parameter then A.classify.apply ((uaPartExterior d).apply parameter)
    else B.classify.apply ((uaPartExterior d).apply parameter)
  natural parameter sub := by
    change russellUniverse.restrict
      (if leftChoice parameter then A.classify.apply ((uaPartExterior d).apply parameter)
        else B.classify.apply ((uaPartExterior d).apply parameter)) sub =
        if leftChoice ((uaContext d).restrict parameter sub) then
          A.classify.apply ((uaPartExterior d).apply ((uaContext d).restrict parameter sub))
        else B.classify.apply ((uaPartExterior d).apply ((uaContext d).restrict parameter sub))
    rw [leftChoice_natural]
    cases selected : leftChoice parameter
    · simp only [Bool.false_eq_true, ↓reduceIte]
      exact ((uaPartExterior d).thenMap B.classify).natural parameter sub
    · simp only [↓reduceIte]
      exact ((uaPartExterior d).thenMap A.classify).natural parameter sub

def uaPart (A B : RussellCode.{u} d) : Fibrant.{0,u} (uaContext d) :=
  decodeFibrant (uaPartCodes A B)

def uaBase (B : RussellCode.{u} d) : Fibrant.{0,u} (representable (d+1)) :=
  B.reindex (uaExterior d)

theorem uaPart_endpoint (A B : RussellCode.{u} d) (side : Bool) :
    (uaPart A B).reindex (uaEndpointMap d side) = if side then B else A := by
  rw [uaPart, decodeFibrant_reindex]
  have exterior {e : Nat} (name : (representable d).At e) :
      (uaPartExterior d).apply ((uaEndpointMap d side).apply name) = name :=
    congrArg (fun map => map.apply name) (uaEndpoint_exterior d side)
  have codes : (uaEndpointMap d side).thenMap (uaPartCodes A B) = (if side then B else A).classify := by
    apply Map.equal_of_apply_eq
    intro n name
    change (if leftChoice ((uaEndpointMap d side).apply name) then
      A.classify.apply ((uaPartExterior d).apply ((uaEndpointMap d side).apply name))
      else B.classify.apply ((uaPartExterior d).apply ((uaEndpointMap d side).apply name))) = _
    rw [endpointChoice, exterior]
    cases side <;> rfl
  rw [codes, decodeFibrant_classify]

/-- The branch is constant under restriction because the endpoint
    faces are disjoint and each is stable. -/
def uaSide {d e : Nat} (parameter : (uaContext d).At e) : Bool :=
  !(leftChoice parameter)

theorem uaSide_natural {d e f : Nat} (parameter : (uaContext d).At e) (sub : CubeSub e f) :
    uaSide ((uaContext d).restrict parameter sub) = uaSide parameter :=
  congrArg Bool.not (leftChoice_natural parameter sub)

theorem uaEndpoint_factor {d e : Nat} (parameter : (uaContext d).At e) :
    (uaEndpointMap d (uaSide parameter)).apply ((uaPartExterior d).apply parameter) = parameter := by
  rcases parameter with ⟨name, active⟩
  induction name using Quot.ind with
  | mk sub =>
    rcases active with left | right
    · have selected : uaSide (⟨Quot.mk _ sub, Or.inl left⟩ : (uaContext d).At e) = false :=
        congrArg Bool.not (((leftTest d).exposed_iff (Quot.mk _ sub)).mpr left)
      rw [selected]
      exact Subtype.ext (Quot.sound (Extent.factor_newest false sub left))
    · have off := eq_false_unless_true (fun claimed =>
        uaDisjoint (Quot.mk _ sub) (((leftTest d).exposed_iff (Quot.mk _ sub)).mp claimed) right)
      have selected : uaSide (⟨Quot.mk _ sub, Or.inr right⟩ : (uaContext d).At e) = true :=
        congrArg Bool.not off
      rw [selected]
      exact Subtype.ext (Quot.sound (Extent.factor_newest true sub right))

private theorem uaEndpoint_factor_as {d e : Nat} (parameter : (uaContext d).At e) (side : Bool)
    (chosen : uaSide parameter = side) :
    (uaEndpointMap d side).apply ((uaPartExterior d).apply parameter) = parameter := by
  subst side
  exact uaEndpoint_factor parameter

def uaBranchMap (A B : RussellCode.{u} d) (side : Bool) :
    FamilyMap (if side then B else A).family.projection (uaPart A B).family.projection (uaEndpointMap d side) :=
  (uaPart A B).family.realizedMap (uaEndpointMap d side) (congrArg Fibrant.family (uaPart_endpoint A B side))

def uaBranchLift (A B : RussellCode.{u} d) (side : Bool) : (uaBranchMap A B side).Lift :=
  (uaPart A B).family.realizedLift (uaEndpointMap d side) (congrArg Fibrant.family (uaPart_endpoint A B side))

def uaBranchMember (A B : RussellCode.{u} d) (side : Bool) {e : Nat} (member : (uaPart A B).family.total.At e)
    (chosen : uaSide member.1 = side) : (if side then B else A).family.total.At e :=
  (uaBranchLift A B side).lift ((uaPartExterior d).apply member.1) member
    (uaEndpoint_factor_as member.1 side chosen).symm

theorem uaBranchMember_parameter (A B : RussellCode.{u} d) (side : Bool) {e : Nat}
    (member : (uaPart A B).family.total.At e) (chosen : uaSide member.1 = side) :
    (uaBranchMember A B side member chosen).1 = (uaPartExterior d).apply member.1 :=
  (uaBranchLift A B side).lift_parameter _ _ _

theorem uaBranchMember_value (A B : RussellCode.{u} d) (side : Bool) {e : Nat}
    (member : (uaPart A B).family.total.At e) (chosen : uaSide member.1 = side) :
    (uaBranchMap A B side).value.apply (uaBranchMember A B side member chosen) = member :=
  (uaBranchLift A B side).lift_value _ _ _

theorem uaBranchMember_natural (A B : RussellCode.{u} d) (side : Bool) {e f : Nat}
    (member : (uaPart A B).family.total.At e) (chosen : uaSide member.1 = side) (sub : CubeSub e f) :
    (if side then B else A).family.total.restrict (uaBranchMember A B side member chosen) sub =
      uaBranchMember A B side ((uaPart A B).family.total.restrict member sub) ((uaSide_natural member.1 sub).trans chosen) := by
  let after := (uaPart A B).family.total.restrict member sub
  let choiceAfter := (uaSide_natural member.1 sub).trans chosen
  apply (uaBranchLift A B side).ext
  · exact (congrArg (fun parameter => (representable d).restrict parameter sub)
        (uaBranchMember_parameter A B side member chosen)).trans
      (((uaPartExterior d).natural member.1 sub).trans
        (uaBranchMember_parameter A B side after choiceAfter).symm)
  · exact ((uaBranchMap A B side).value.natural (uaBranchMember A B side member chosen) sub).symm.trans
      ((congrArg (fun point => (uaPart A B).family.total.restrict point sub)
        (uaBranchMember_value A B side member chosen)).trans (uaBranchMember_value A B side after choiceAfter).symm)

def uaBranchForward (A B : RussellCode.{u} d)
    (left : FamilyMap A.family.projection B.family.projection (Map.identityMap (representable d))) (side : Bool) :
    FamilyMap (if side then B else A).family.projection B.family.projection (Map.identityMap (representable d)) := by
  cases side
  · exact left
  · exact FamilyMap.identityFamily B.family.projection

section PatchedMap

variable (A B : RussellCode.{u} d)
variable (left : FamilyMap A.family.projection B.family.projection (Map.identityMap (representable d)))

private def uaPatchedAt (side : Bool) {e : Nat} (member : (uaPart A B).family.total.At e)
    (chosen : uaSide member.1 = side) : (uaBase B).family.total.At e :=
  let branch := uaBranchMember A B side member chosen
  let result := (uaBranchForward A B left side).value.apply branch
  (B.family.reindexLift (uaExterior d)).lift member.1.val result
    (((uaBranchForward A B left side).over branch).trans (uaBranchMember_parameter A B side member chosen))

private theorem uaPatchedAt_parameter (side : Bool) {e : Nat} (member : (uaPart A B).family.total.At e)
    (chosen : uaSide member.1 = side) :
    (uaPatchedAt A B left side member chosen).1 = member.1.val := rfl

theorem uaPatchedAt_value (side : Bool) {e : Nat} (member : (uaPart A B).family.total.At e)
    (chosen : uaSide member.1 = side) :
    (B.family.reindexFamilyMap (uaExterior d)).value.apply (uaPatchedAt A B left side member chosen) =
      (uaBranchForward A B left side).value.apply (uaBranchMember A B side member chosen) :=
  (B.family.reindexLift (uaExterior d)).lift_value _ _ _

private theorem uaPatchedAt_natural (side : Bool) {e f : Nat}
    (member : (uaPart A B).family.total.At e) (chosen : uaSide member.1 = side) (sub : CubeSub e f) :
    (uaBase B).family.total.restrict (uaPatchedAt A B left side member chosen) sub =
      uaPatchedAt A B left side ((uaPart A B).family.total.restrict member sub) ((uaSide_natural member.1 sub).trans chosen) := by
  apply (B.family.reindexLift (uaExterior d)).ext
  · rfl
  · refine ((B.family.reindexFamilyMap (uaExterior d)).value.natural (uaPatchedAt A B left side member chosen) sub).symm.trans ?_
    refine (congrArg (fun point => B.family.total.restrict point sub) (uaPatchedAt_value A B left side member chosen)).trans ?_
    refine ((uaBranchForward A B left side).value.natural (uaBranchMember A B side member chosen) sub).trans ?_
    exact (congrArg (uaBranchForward A B left side).value.apply (uaBranchMember_natural A B side member chosen sub)).trans
      (uaPatchedAt_value A B left side _ _).symm

private theorem uaPatchedAt_choice {side next : Bool} {e : Nat} (member : (uaPart A B).family.total.At e)
    (chosen : uaSide member.1 = side) (after : uaSide member.1 = next) :
    uaPatchedAt A B left side member chosen = uaPatchedAt A B left next member after := by
  have same := chosen.symm.trans after
  cases same
  rfl

/-- Prescribe the supplied relative map on the zero face and the
    identity on the one face. -/
def uaPatchedForward : Map (uaPart A B).family.total (uaBase B).family.total where
  apply member := uaPatchedAt A B left (uaSide member.1) member rfl
  natural member sub := by
    exact (uaPatchedAt_natural A B left (uaSide member.1) member rfl sub).trans
      (uaPatchedAt_choice A B left ((uaPart A B).family.total.restrict member sub) _ rfl)

theorem uaPatchedForward_over {e : Nat} (member : (uaPart A B).family.total.At e) :
    ((uaPatchedForward A B left).apply member).1 = member.1.val := rfl

theorem uaPatchedForward_value (side : Bool) {e : Nat} (member : (uaPart A B).family.total.At e)
    (chosen : uaSide member.1 = side) :
    (B.family.reindexFamilyMap (uaExterior d)).value.apply ((uaPatchedForward A B left).apply member) =
      (uaBranchForward A B left side).value.apply (uaBranchMember A B side member chosen) := by
  exact (congrArg (B.family.reindexFamilyMap (uaExterior d)).value.apply (uaPatchedAt_choice A B left member rfl chosen)).trans
    (uaPatchedAt_value A B left side member chosen)

end PatchedMap

def uaGlueInput (A B : RussellCode.{u} d)
    (forward : Map (uaPart A B).family.total (uaBase B).family.total)
    (over : ∀ {e : Nat} (value : (uaPart A B).family.total.At e), (forward.apply value).1 = value.1.val) :
    DisplayedGlueInput.{u} (representable (d+1)) where
  face := (uaExtent d).asFace
  base := uaBase B
  part := uaPart A B
  forward := forward
  over := over
  test := uaTest d
  presented := (uaExtent d).original_presentation
    (Cofibrations.original.union (Extent.newest_allowed d false) (Extent.newest_allowed d true))

/-- The code path supplied by CCHM Glue from an actual two-face
    equivalence system. Its endpoints have the selected compositions of
    the given codes. -/
def uaCode (A B : RussellCode.{u} d)
    (forward : Map (uaPart A B).family.total (uaBase B).family.total)
    (over : ∀ {e : Nat} (value : (uaPart A B).family.total.At e), (forward.apply value).1 = value.1.val)
    (extension : Data.FibreExtension (data := (uaGlueInput A B forward over).glueData)
      (cof := Cofibrations.original)) : RussellCode.{u} (d+1) :=
  (uaGlueInput A B forward over).normalizedGlueCode extension

theorem uaCode_endpoint (A B : RussellCode.{u} d)
    (forward : Map (uaPart A B).family.total (uaBase B).family.total)
    (over : ∀ {e : Nat} (value : (uaPart A B).family.total.At e), (forward.apply value).1 = value.1.val)
    (extension : Data.FibreExtension (data := (uaGlueInput A B forward over).glueData)
      (cof := Cofibrations.original)) (side : Bool) :
    russellUniverse.restrict (uaCode A B forward over extension) (CubeSub.close side) = if side then B else A := by
  let input := uaGlueInput A B forward over
  let code := uaCode A B forward over extension
  let endpoint := uaEndpointMap d side
  have included : endpoint.thenMap input.includeFace = cubeMap (CubeSub.close side) :=
    uaEndpoint_include d side
  change code.reindex (cubeMap (CubeSub.close side)) = _
  exact (congrArg code.reindex included.symm).trans ((code.reindex_compose input.includeFace endpoint).symm.trans
    ((congrArg (fun type : Fibrant.{0,u} (uaContext d) => type.reindex endpoint)
      (input.normalizedGlueCode_reindex_face extension)).trans (uaPart_endpoint A B side)))

def pathOfCodes (A B : RussellCode.{u} d) : PathLine (representable d) universeProjection.{u} where
  line _ := ()
  natural _ _ := rfl
  endpoint side := (if side then B else A).classify
  endpoint_at _ _ := rfl

def uaPath (A B : RussellCode.{u} d)
    (forward : Map (uaPart A B).family.total (uaBase B).family.total)
    (over : ∀ {e : Nat} (value : (uaPart A B).family.total.At e), (forward.apply value).1 = value.1.val)
    (extension : Data.FibreExtension (data := (uaGlueInput A B forward over).glueData)
      (cof := Cofibrations.original)) : (pathOfCodes A B).Member (genericCube d) where
  value := uaCode A B forward over extension
  atLine := rfl
  endpoint side := (uaCode_endpoint A B forward over extension side).trans
    ((if side then B else A).classify_generic).symm

noncomputable def fibrantPathOfCodes (A B : RussellCode.{u} d) : Fibrant.{0,u+1} (representable d) :=
  (pathOfCodes A B).fibrant universeKan

end NatCubical.Glue.Sections.Russell
