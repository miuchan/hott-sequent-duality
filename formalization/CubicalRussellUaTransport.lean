import CubicalRussellEquivPathPatch
import CubicalRussellPathEquivalence
import CubicalUnglueTransport

namespace NatCubical.Glue.Sections.Russell

open BoundSides (CubeSub)

universe u

private theorem second_heq {index : Type} {fibre : index → Type u} {left right : Sigma fibre} (equal : left = right) :
    HEq left.2 right.2 := by
  subst right
  rfl

private theorem cast_heq {X Y : Type u} (equal : X = Y) (value : X) : HEq (cast equal value) value := by
  subst Y
  rfl

abbrev uaLiftName {d e : Nat} (name : (representable d).At e) : (representable (d+1)).At (e+1) :=
  (representableTypeLine d).line name

theorem uaLiftName_end {d e : Nat} (name : (representable d).At e) (side : Bool) :
    (representable (d+1)).restrict (uaLiftName name) (CubeSub.close side) =
      (cubeMap (CubeSub.close side : CubeSub (d+1) d)).apply name := by
  induction name using Quot.ind with
  | mk sub => exact congrArg (Quot.mk _) (CubeSub.lift_close sub side)

theorem uaLiftName_exterior {d e : Nat} (name : (representable d).At e) :
    (uaExterior d).apply (uaLiftName name) = (representable d).restrict name CubeSub.weaken := by
  induction name using Quot.ind with
  | mk sub => exact congrArg (Quot.mk _) (weaken_lift sub)

theorem uaLiftName_natural {d e f : Nat} (name : (representable d).At e) (sub : CubeSub e f) :
    (representable (d+1)).restrict (uaLiftName name) sub.lift =
      uaLiftName ((representable d).restrict name sub) := by
  induction name using Quot.ind with
  | mk first => exact congrArg (Quot.mk _) (CubeSub.lift_compose first sub)

theorem uaSide_endpoint {d e : Nat} (side : Bool) (name : (representable d).At e) :
    uaSide ((uaEndpointMap d side).apply name) = side := by
  induction name using Quot.ind with
  | mk sub =>
    let atRoot := (uaEndpointMap d side).apply (genericCube d)
    have generated := (uaEndpointMap d side).natural (genericCube d) sub
    change uaSide ((uaEndpointMap d side).apply ((representable d).restrict (genericCube d) sub)) = side
    rw [← generated, uaSide_natural]
    cases side <;> rfl

private theorem uaExterior_endpoint {d e : Nat} (name : (representable d).At e) (side : Bool) :
    (uaExterior d).apply ((cubeMap (CubeSub.close side : CubeSub (d+1) d)).apply name) = name :=
  congrArg (fun map => map.apply name) (uaEndpoint_exterior d side)

namespace UATransport

variable (A B : RussellCode.{u} d)
variable (map : FamilyMap A.family.projection B.family.projection (Map.identityMap (representable d)))
variable (equiv : Data.FibreExtension (data := Data.fullFibreData map) (cof := Cofibrations.original))

abbrev input := uaGlueInput A B (uaPatchedForward A B map) (uaPatchedForward_over A B map)
abbrev extension := uaPatchedExtension A B map equiv
abbrev code := uaCode A B (uaPatchedForward A B map) (uaPatchedForward_over A B map) (extension A B map equiv)

def endpointMap (side : Bool) :
    FamilyMap (if side then B else A).family.projection (code A B map equiv).family.projection
      (cubeMap (CubeSub.close side)) :=
  let box := code A B map equiv
  box.family.realizedMap (cubeMap (CubeSub.close side))
    (congrArg Fibrant.family (uaCode_endpoint A B (uaPatchedForward A B map) (uaPatchedForward_over A B map)
      (extension A B map equiv) side))

def endpointLift (side : Bool) : (endpointMap A B map equiv side).Lift :=
  (code A B map equiv).family.realizedLift (cubeMap (CubeSub.close side))
    (congrArg Fibrant.family (uaCode_endpoint A B (uaPatchedForward A B map) (uaPatchedForward_over A B map)
      (extension A B map equiv) side))

private theorem branchMember_roundtrip {e : Nat} (side : Bool)
    (value : (if side then B else A).family.total.At e)
    (chosen : uaSide ((uaBranchMap A B side).value.apply value).1 = side) :
    uaBranchMember A B side ((uaBranchMap A B side).value.apply value) chosen = value := by
  let branch := (uaBranchMap A B side).value.apply value
  apply (uaBranchLift A B side).ext
  · exact (uaBranchMember_parameter A B side branch chosen).trans
      ((congrArg (uaPartExterior d).apply ((uaBranchMap A B side).over value)).trans
        (congrArg (fun map => map.apply value.1) (uaEndpoint_exterior d side)))
  · exact uaBranchMember_value A B side branch chosen

theorem projected_forward_endpoint {e : Nat} (side : Bool) (value : (if side then B else A).family.total.At e) :
    (B.family.reindexFamilyMap (uaExterior d)).value.apply
      ((uaPatchedForward A B map).apply ((uaBranchMap A B side).value.apply value)) =
    (uaBranchForward A B map side).value.apply value := by
  let branch := (uaBranchMap A B side).value.apply value
  have chosen : uaSide branch.1 = side :=
    (congrArg uaSide ((uaBranchMap A B side).over value)).trans (uaSide_endpoint side value.1)
  exact (uaPatchedForward_value A B map side branch chosen).trans
    (congrArg (uaBranchForward A B map side).value.apply (branchMember_roundtrip A B side value chosen))

private theorem endpoint_active {e : Nat} (side : Bool) (value : (if side then B else A).family.total.At e) :
    (input A B map).face.holds ((endpointMap A B map equiv side).value.apply value).1 := by
  have factors : ((endpointMap A B map equiv side).value.apply value).1 =
      ((uaEndpointMap d side).apply value.1).val :=
    (endpointMap A B map equiv side).over value
  exact factors.symm ▸ ((uaEndpointMap d side).apply value.1).property

theorem encoded_endpoint_base {e : Nat} (side : Bool) (value : (if side then B else A).family.total.At e) :
    (B.family.reindexFamilyMap (uaExterior d)).value.apply
      (((input A B map).normalizedGlueEncode.apply ((endpointMap A B map equiv side).value.apply value)).2.base) =
      (uaBranchForward A B map side).value.apply value := by
  let glue := input A B map
  let decoded := (endpointMap A B map equiv side).value.apply value
  let active := endpoint_active A B map equiv side value
  let part : glue.part.family.total.At e :=
    ⟨⟨decoded.1, active⟩, cast (glue.normalizedGlueFibre_active decoded.1 active) decoded.2⟩
  let branch := (uaBranchMap A B side).value.apply value
  have samePart : part = branch := by
    apply Sigma.ext
    · exact Subtype.ext (((endpointMap A B map equiv side).over value).trans
        (congrArg Subtype.val ((uaBranchMap A B side).over value)).symm)
    · exact (cast_heq _ decoded.2).trans
        (((code A B map equiv).family.realizedMap_value _ _ value).trans
          ((uaPart A B).family.realizedMap_value _ _ value).symm)
  have rawBase : (glue.normalizedGlueEncode.apply decoded).2.base = glue.glueData.forward.apply part :=
    congrArg Data.Value.base (glue.normalizedGlueEncodeAt_active decoded.2 active)
  exact (congrArg (B.family.reindexFamilyMap (uaExterior d)).value.apply
    (rawBase.trans (congrArg glue.glueData.forward.apply samePart))).trans
    (projected_forward_endpoint A B map side value)

abbrev actualPath := uaPathOfEquivalence A B map equiv
abbrev transported := (pathToEquivalence A B (actualPath A B map equiv)).forward

private theorem include_member {base : Presheaf.{w}} {context : Presheaf.{v}}
    (line : NaturalTypeLine base context) (ambient : Fibrant.{v,u} context) (side : Bool)
    {endpoint : Fibrant.{w,u} base} (same : line.endType ambient side = endpoint)
    (value : endpoint.family.total.At e) : HEq ((line.includeEndpoint ambient side same).value.apply value).2 value.2 := by
  subst endpoint
  rfl

private theorem pathInclude_eq {e : Nat} (side : Bool) (value : (if side then B else A).family.total.At e) :
    (codePathInclude A B (actualPath A B map equiv) side).value.apply value =
      (endpointMap A B map equiv side).value.apply value := by
  apply Sigma.ext
  · exact ((codePathInclude A B (actualPath A B map equiv) side).over value).trans
      ((congrArg (fun name => name.apply value.1) (representableTypeLine_end d side)).trans
        ((endpointMap A B map equiv side).over value).symm)
  · exact (include_member (representableTypeLine d) (code A B map equiv) side
      (typeLine_end A B (actualPath A B map equiv) side) value).trans
      ((code A B map equiv).family.realizedMap_value _ _ value).symm

private theorem forward_named_eq {family : Presheaf.{u}} {context : Presheaf.{v}} {over : Map family context}
    (kan : Kan Cofibrations.original over) {first next : context.At (e+1)} {a b : family.At e}
    (line : first = next) (cap : a = b) (firstAt : over.apply a = context.restrict first (CubeSub.close false))
    (nextAt : over.apply b = context.restrict next (CubeSub.close false)) :
    kan.lineForward first a firstAt = kan.lineForward next b nextAt := by
  subst next b
  rfl

private theorem lowerAt {e : Nat} (value : A.family.total.At e) :
    ((endpointMap A B map equiv false).value.apply value).1 =
      (representable (d+1)).restrict (uaLiftName value.1) (CubeSub.close false) :=
  ((endpointMap A B map equiv false).over value).trans (uaLiftName_end value.1 false).symm

theorem transport_composite {e : Nat} (value : A.family.total.At e) :
    (endpointMap A B map equiv true).value.apply ((transported A B map equiv).value.apply value) =
      (code A B map equiv).kan.lineForward (uaLiftName value.1)
        ((endpointMap A B map equiv false).value.apply value) (lowerAt A B map equiv value) := by
  let path := actualPath A B map equiv
  let upper := (pathToEquivalence A B path).forward.value.apply value
  exact (pathInclude_eq A B map equiv true upper).symm.trans
    ((pathToEquivalence_transport A B path value).trans
      (forward_named_eq (code A B map equiv).kan rfl (pathInclude_eq A B map equiv false value)
        ((codePathInclude A B path false).over value) (lowerAt A B map equiv value)))

def rawBox {e : Nat} (value : A.family.total.At e) : Box (input A B map).glueData.contextMap e :=
  let decoded := (endpointMap A B map equiv false).value.apply value
  Box.emptyLine (uaLiftName value.1) ((input A B map).normalizedGlueEncode.apply decoded)
    (lowerAt A B map equiv value)

abbrev rawKan :=
  (input A B map).glueData.cchmGlueKan (input A B map).base.kan (input A B map).part.kan
    (input A B map).test (input A B map).presented (extension A B map equiv)

theorem encoded_transport {e : Nat} (value : A.family.total.At e) :
    (input A B map).normalizedGlueEncode.apply
      ((endpointMap A B map equiv true).value.apply ((transported A B map equiv).value.apply value)) =
    (rawKan A B map equiv).compose (rawBox A B map equiv value) (Extent.empty_allowed e) := by
  let glue := input A B map
  let first := Box.emptyLine (over := (code A B map equiv).family.projection) (uaLiftName value.1)
    ((endpointMap A B map equiv false).value.apply value) (lowerAt A B map equiv value)
  let shifted := first.map glue.normalizedGlueEncode (targetOver := glue.glueData.contextMap) (fun _ => rfl)
  have exactBox : shifted = rawBox A B map equiv value := by
    apply Box.ext_components
    · rfl
    · rfl
    · rfl
    · intro f sub active _
      exact (Extent.empty_elim active).elim
  exact (congrArg glue.normalizedGlueEncode.apply (transport_composite A B map equiv value)).trans
    ((glue.normalizedGlueEncode_decode ((rawKan A B map equiv).compose shifted (Extent.empty_allowed e))).trans
      ((rawKan A B map equiv).compose_equal exactBox _ _))

abbrev projectBase := B.family.reindexFamilyMap (uaExterior d)

def baseBox {e : Nat} (value : A.family.total.At e) : Box B.family.projection e :=
  Box.emptyLine ((representable d).restrict value.1 CubeSub.weaken) (map.value.apply value)
    ((map.over value).trans (restrict_weaken_close (representable d) value.1 false).symm)

theorem project_baseBox {e : Nat} (value : A.family.total.At e) :
    (projectBase B).mapBox (Data.unglueBox (rawBox A B map equiv value)) = baseBox A B map value := by
  apply Box.ext_components
    (left := (projectBase B).mapBox (Data.unglueBox (rawBox A B map equiv value)))
    (right := baseBox A B map value)
  · exact uaLiftName_exterior value.1
  · rfl
  · exact encoded_endpoint_base A B map equiv false value
  · intro f sub active _
    exact (Extent.empty_elim active).elim

theorem project_approximation {e : Nat} (value : A.family.total.At e) :
    (projectBase B).value.apply
      (Data.approximation (input A B map).base.kan (rawBox A B map equiv value) (Extent.empty_allowed e)) =
      B.kan.compose (baseBox A B map value) (Extent.empty_allowed e) := by
  let box := Data.unglueBox (rawBox A B map equiv value)
  exact ((B.reindex_preserves (uaExterior d)) box (Extent.empty_allowed e)).trans
    (B.kan.compose_equal (project_baseBox A B map equiv value) _ _)

def projectedCorrectionPath {e : Nat} (value : A.family.total.At e) : B.family.total.At (e+1) :=
  let glue := input A B map
  (projectBase B).value.apply (Data.unglueCompositionPath (data := glue.glueData) glue.base.kan glue.part.kan glue.test glue.presented
    (extension A B map equiv) (rawBox A B map equiv value) (Extent.empty_allowed e))

theorem projectedCorrectionPath_at {e : Nat} (value : A.family.total.At e) :
    (projectedCorrectionPath A B map equiv value).1 = (representable d).restrict value.1 CubeSub.weaken := by
  let glue := input A B map
  let original := rawBox A B map equiv value
  let path := Data.unglueCompositionPath (data := glue.glueData) glue.base.kan glue.part.kan glue.test glue.presented
    (extension A B map equiv) original (Extent.empty_allowed e)
  have endSite : (uaExterior d).apply original.upper = value.1 :=
    (congrArg (uaExterior d).apply (uaLiftName_end value.1 true)).trans (uaExterior_endpoint value.1 true)
  exact ((projectBase B).over path).trans
    ((congrArg (uaExterior d).apply (Data.unglueCompositionPath_at (data := glue.glueData) glue.base.kan glue.part.kan glue.test
      glue.presented (extension A B map equiv) original (Extent.empty_allowed e))).trans
      (((uaExterior d).natural original.upper CubeSub.weaken).symm.trans
        (congrArg (fun name => (representable d).restrict name CubeSub.weaken) endSite)))

theorem projectedCorrectionPath_lower {e : Nat} (value : A.family.total.At e) :
    B.family.total.restrict (projectedCorrectionPath A B map equiv value) (CubeSub.close false) =
      B.kan.compose (baseBox A B map value) (Extent.empty_allowed e) := by
  let glue := input A B map
  let original := rawBox A B map equiv value
  let path := Data.unglueCompositionPath (data := glue.glueData) glue.base.kan glue.part.kan glue.test glue.presented
    (extension A B map equiv) original (Extent.empty_allowed e)
  exact ((projectBase B).value.natural path (CubeSub.close false)).trans
    ((congrArg (projectBase B).value.apply (Data.unglueCompositionPath_lower (data := glue.glueData) glue.base.kan glue.part.kan
        glue.test glue.presented (extension A B map equiv) original (Extent.empty_allowed e))).trans
      (project_approximation A B map equiv value))

theorem projectedCorrectionPath_upper {e : Nat} (value : A.family.total.At e) :
    B.family.total.restrict (projectedCorrectionPath A B map equiv value) (CubeSub.close true) =
      (transported A B map equiv).value.apply value := by
  let glue := input A B map
  let original := rawBox A B map equiv value
  let path := Data.unglueCompositionPath (data := glue.glueData) glue.base.kan glue.part.kan glue.test glue.presented
    (extension A B map equiv) original (Extent.empty_allowed e)
  let output := (transported A B map equiv).value.apply value
  exact ((projectBase B).value.natural path (CubeSub.close true)).trans
    ((congrArg (projectBase B).value.apply (Data.unglueCompositionPath_upper (data := glue.glueData) glue.base.kan glue.part.kan
        glue.test glue.presented (extension A B map equiv) original (Extent.empty_allowed e))).trans
      ((congrArg (fun value => (projectBase B).value.apply (glue.glueData.unglue.apply value))
          (encoded_transport A B map equiv value).symm).trans
        (encoded_endpoint_base A B map equiv true output)))

abbrev basePath {e : Nat} (value : A.family.total.At e) : B.family.total.At (e+1) :=
  B.kan.cchmFilling.fill (baseBox A B map value) (Extent.empty_allowed e)

theorem basePath_at {e : Nat} (value : A.family.total.At e) :
    (basePath A B map value).1 = (representable d).restrict value.1 CubeSub.weaken :=
  B.kan.cchmFilling.atParameter (baseBox A B map value) (Extent.empty_allowed e)

theorem paths_join {e : Nat} (value : A.family.total.At e) :
    B.family.total.restrict (basePath A B map value) (CubeSub.close true) =
      B.family.total.restrict (projectedCorrectionPath A B map equiv value) (CubeSub.close false) :=
  (B.kan.cchmFilling.upper _ _).trans (projectedCorrectionPath_lower A B map equiv value).symm

/-- The pointwise homotopy in the actual target type comparing the
    supplied map with decoded forward transport along its ua path. -/
def homotopy {e : Nat} (value : A.family.total.At e) : B.family.total.At (e+1) :=
  B.kan.concatenate value.1 (basePath A B map value) (projectedCorrectionPath A B map equiv value)
    (basePath_at A B map value) (projectedCorrectionPath_at A B map equiv value) (paths_join A B map equiv value)

theorem homotopy_end {e : Nat} (value : A.family.total.At e) (side : Bool) :
    B.family.total.restrict (homotopy A B map equiv value) (CubeSub.close side) =
      if side then (transported A B map equiv).value.apply value else map.value.apply value := by
  have first := B.kan.concatenate_end value.1 (basePath A B map value) (projectedCorrectionPath A B map equiv value)
    (basePath_at A B map value) (projectedCorrectionPath_at A B map equiv value) (paths_join A B map equiv value) side
  cases side
  · exact first.trans (B.kan.cchmFilling.lower _ _)
  · exact first.trans (projectedCorrectionPath_upper A B map equiv value)

theorem homotopy_at {e : Nat} (value : A.family.total.At e) :
    (homotopy A B map equiv value).1 = (representable d).restrict value.1 CubeSub.weaken :=
  B.kan.concatenate_at value.1 (basePath A B map value) (projectedCorrectionPath A B map equiv value) (basePath_at A B map value) (projectedCorrectionPath_at A B map equiv value)
    (paths_join A B map equiv value)

theorem rawBox_pull {e f : Nat} (value : A.family.total.At e) (sub : CubeSub e f) :
    (rawBox A B map equiv value).pull sub = rawBox A B map equiv (A.family.total.restrict value sub) := by
  let glue := input A B map
  let enter := (endpointMap A B map equiv false).value
  apply Box.ext_components
    (left := (rawBox A B map equiv value).pull sub)
    (right := rawBox A B map equiv (A.family.total.restrict value sub))
  · exact uaLiftName_natural value.1 sub
  · exact Extent.formula_pull (.bottom : BoundSides.Dimension e) sub
  · exact (glue.normalizedGlueEncode.natural (enter.apply value) sub).trans
      (congrArg glue.normalizedGlueEncode.apply (enter.natural value sub))
  · intro g next before after
    exact (Extent.empty_elim after).elim

theorem baseBox_pull {e f : Nat} (value : A.family.total.At e) (sub : CubeSub e f) :
    (baseBox A B map value).pull sub = baseBox A B map (A.family.total.restrict value sub) := by
  apply Box.ext_components
    (left := (baseBox A B map value).pull sub) (right := baseBox A B map (A.family.total.restrict value sub))
  · exact restrict_weaken_lift (representable d) value.1 sub
  · exact Extent.formula_pull (.bottom : BoundSides.Dimension e) sub
  · exact map.value.natural value sub
  · intro g next before after
    exact (Extent.empty_elim after).elim

theorem basePath_natural {e f : Nat} (value : A.family.total.At e) (sub : CubeSub e f) :
    B.family.total.restrict (basePath A B map value) sub.lift = basePath A B map (A.family.total.restrict value sub) :=
  (B.kan.cchmFilling.natural (baseBox A B map value) (Extent.empty_allowed e) sub).trans
    (B.kan.cchmFilling.fill_equal (baseBox_pull A B map value sub) _ (Extent.empty_allowed f))

theorem projectedCorrectionPath_natural {e f : Nat} (value : A.family.total.At e) (sub : CubeSub e f) :
    B.family.total.restrict (projectedCorrectionPath A B map equiv value) sub.lift =
      projectedCorrectionPath A B map equiv (A.family.total.restrict value sub) := by
  let glue := input A B map
  let original := rawBox A B map equiv value
  let path := Data.unglueCompositionPath (data := glue.glueData) glue.base.kan glue.part.kan glue.test glue.presented
    (extension A B map equiv) original (Extent.empty_allowed e)
  exact ((projectBase B).value.natural path sub.lift).trans
    (congrArg (projectBase B).value.apply
      ((Data.unglueCompositionPath_natural (data := glue.glueData) glue.base.kan glue.part.kan glue.test glue.presented
        (extension A B map equiv) original (Extent.empty_allowed e) sub).trans
      (Data.unglueCompositionPath_congr (data := glue.glueData) glue.base.kan glue.part.kan glue.test glue.presented
        (extension A B map equiv) _ _ (rawBox_pull A B map equiv value sub) (Extent.empty_allowed f))))

theorem homotopy_natural {e f : Nat} (value : A.family.total.At e) (sub : CubeSub e f) :
    B.family.total.restrict (homotopy A B map equiv value) sub.lift =
      homotopy A B map equiv (A.family.total.restrict value sub) := by
  let first := basePath A B map value
  let last := projectedCorrectionPath A B map equiv value
  let moved := A.family.total.restrict value sub
  let nextFirst := basePath A B map moved
  let nextLast := projectedCorrectionPath A B map equiv moved
  have firstEq := basePath_natural A B map value sub
  have lastEq := projectedCorrectionPath_natural A B map equiv value sub
  have firstAt : (B.family.total.restrict first sub.lift).1 = (representable d).restrict moved.1 CubeSub.weaken :=
    (congrArg Sigma.fst firstEq).trans (basePath_at A B map moved)
  have lastAt : (B.family.total.restrict last sub.lift).1 = (representable d).restrict moved.1 CubeSub.weaken :=
    (congrArg Sigma.fst lastEq).trans (projectedCorrectionPath_at A B map equiv moved)
  have same :
      B.family.total.restrict (B.family.total.restrict first sub.lift) (CubeSub.close true) =
        B.family.total.restrict (B.family.total.restrict last sub.lift) (CubeSub.close false) :=
    (congrArg (fun path => B.family.total.restrict path (CubeSub.close true)) firstEq).trans
      ((paths_join A B map equiv moved).trans
        (congrArg (fun path => B.family.total.restrict path (CubeSub.close false)) lastEq).symm)
  exact (B.kan.concatenate_natural value.1 first last (basePath_at A B map value)
    (projectedCorrectionPath_at A B map equiv value) (paths_join A B map equiv value) sub firstAt lastAt same).trans
    (B.kan.concatenate_congr moved.1 (B.family.total.restrict first sub.lift)
      (B.family.total.restrict last sub.lift) firstAt lastAt same firstEq lastEq
      (basePath_at A B map moved) (projectedCorrectionPath_at A B map equiv moved) (paths_join A B map equiv moved))

def intervalProduct (family : Presheaf.{u}) : Presheaf.{u} where
  At d := family.At d × (representable 1).At d
  restrict value sub := (family.restrict value.1 sub, (representable 1).restrict value.2 sub)
  identity value := Prod.ext (family.identity value.1) ((representable 1).identity value.2)
  compose value first next := Prod.ext (family.compose value.1 first next) ((representable 1).compose value.2 first next)
  congruent := by
    intro d e value first next same
    exact Prod.ext (family.congruent value.1 same) ((representable 1).congruent value.2 same)

def intervalEndpoint {e : Nat} (side : Bool) : (representable 1).At e :=
  Quot.mk _ (fun _ => if side then .top else .bottom)

/-- The pointwise lines assemble into an actual relative homotopy,
    including evaluation at arbitrary De Morgan expressions. -/
def homotopyMap : Map (intervalProduct A.family.total) B.family.total where
  apply value := Quot.lift
    (fun position => B.family.total.restrict (homotopy A B map equiv value.1) (substituteNewest (position 0)))
    (fun _ _ same => B.family.total.congruent _ (substituteNewest_equiv (same 0))) value.2
  natural value sub := by
    rcases value with ⟨point, position⟩
    induction position using Quot.ind with
    | mk name =>
      change B.family.total.restrict (B.family.total.restrict (homotopy A B map equiv point)
        (substituteNewest (name 0))) sub =
          B.family.total.restrict (homotopy A B map equiv (A.family.total.restrict point sub))
            (substituteNewest ((name 0).subst sub))
      rw [B.family.total.compose, substituteNewest_restrict, ← B.family.total.compose, homotopy_natural]

theorem homotopyMap_endpoint {e : Nat} (value : A.family.total.At e) (side : Bool) :
    (homotopyMap A B map equiv).apply ⟨value, intervalEndpoint side⟩ =
      if side then (transported A B map equiv).value.apply value else map.value.apply value := by
  cases side
  · exact homotopy_end A B map equiv value false
  · exact homotopy_end A B map equiv value true

theorem homotopyMap_at {e : Nat} (value : A.family.total.At e) (position : (representable 1).At e) :
    ((homotopyMap A B map equiv).apply ⟨value, position⟩).1 = value.1 := by
  induction position using Quot.ind with
  | mk name =>
    change (representable d).restrict (homotopy A B map equiv value).1 (substituteNewest (name 0)) = value.1
    rw [homotopy_at, (representable d).compose]
    have collapse : CubeSub.weaken.thenDo (substituteNewest (name 0)) = CubeSub.identity := rfl
    rw [collapse, (representable d).identity]

end UATransport

end NatCubical.Glue.Sections.Russell
