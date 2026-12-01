import CubicalRussellPathEquivalence
import CubicalRelativeFibreFace

namespace NatCubical.Glue.Sections.Russell

open BoundSides (CubeSub Dimension)

universe u

namespace JoinLine

/-- Old exterior coordinates are unchanged. The path coordinate of P
    is the join of the persistent coordinate i and the new coordinate k. -/
def connection (d : Nat) : CubeSub (d+1) ((d+1)+1) :=
  Fin.cases (.join (.literal 0 true) (.literal (Fin.succ (0 : Fin (d+1))) true))
    (fun coordinate => .literal coordinate.succ.succ true)

theorem k_zero (d : Nat) :
    CubeEquivalent ((connection d).thenDo (CubeSub.close false)) CubeSub.identity := by
  intro name valuation
  refine Fin.cases ?_ (fun _ => rfl) name
  rfl

theorem k_one (d : Nat) :
    CubeEquivalent ((connection d).thenDo (CubeSub.close true))
      ((CubeSub.close true : CubeSub (d+1) d).thenDo CubeSub.weaken) := by
  intro name valuation
  refine Fin.cases ?_ (fun _ => rfl) name
  rfl

theorem i_zero (d : Nat) :
    CubeEquivalent ((connection d).thenDo (CubeSub.close false).lift) CubeSub.identity := by
  intro name valuation
  refine Fin.cases ?_ (fun _ => rfl) name
  change (valuation (0, true) || false) = valuation (0, true)
  simp

theorem i_one (d : Nat) :
    CubeEquivalent ((connection d).thenDo (CubeSub.close true).lift)
      ((CubeSub.close true : CubeSub (d+1) d).thenDo CubeSub.weaken) := by
  intro name valuation
  refine Fin.cases ?_ (fun _ => rfl) name
  change (valuation (0, true) || true) = true
  simp

def naturalLine (d : Nat) : NaturalTypeLine (representable (d+1)) (representable (d+1)) where
  line parameter := (cubeMap (connection d)).apply ((representableTypeLine (d+1)).line parameter)
  natural parameter sub :=
    ((cubeMap (connection d)).natural ((representableTypeLine (d+1)).line parameter) sub.lift).trans
      (congrArg (cubeMap (connection d)).apply ((representableTypeLine (d+1)).natural parameter sub))

theorem sourceMap (d : Nat) : (naturalLine d).endMap false = Map.identityMap (representable (d+1)) := by
  apply Map.equal_of_apply_eq
  intro e parameter
  induction parameter using Quot.ind with
  | mk sub =>
    change (Quot.mk _ (((connection d).thenDo sub.lift).thenDo (CubeSub.close false)) :
      (representable (d+1)).At e) = Quot.mk _ sub
    rw [cube_compose, CubeSub.lift_close, ← cube_compose]
    exact (Quot.sound ((k_zero d).after sub)).trans (congrArg (Quot.mk _) (cube_left_identity sub))

theorem targetMap (d : Nat) :
    (naturalLine d).endMap true = (uaExterior d).thenMap (cubeMap (CubeSub.close true)) := by
  apply Map.equal_of_apply_eq
  intro e parameter
  induction parameter using Quot.ind with
  | mk sub =>
    change (Quot.mk _ (((connection d).thenDo sub.lift).thenDo (CubeSub.close true)) :
      (representable (d+1)).At e) = Quot.mk _ ((CubeSub.close true).thenDo (CubeSub.weaken.thenDo sub))
    rw [cube_compose, CubeSub.lift_close, ← cube_compose]
    exact (Quot.sound ((k_one d).after sub)).trans (congrArg (Quot.mk _) (cube_compose _ _ _))

theorem on_left {d e : Nat} (parameter : (representable d).At e) :
    (naturalLine d).line ((cubeMap (CubeSub.close false)).apply parameter) =
      (representableTypeLine d).line parameter := by
  induction parameter using Quot.ind with
  | mk sub =>
    change (Quot.mk _ ((connection d).thenDo ((CubeSub.close false).thenDo sub).lift) :
      (representable (d+1)).At (e+1)) = Quot.mk _ sub.lift
    rw [← CubeSub.lift_compose, ← cube_compose]
    exact (Quot.sound ((i_zero d).after sub.lift)).trans (congrArg (Quot.mk _) (cube_left_identity sub.lift))

theorem on_right {d e : Nat} (parameter : (representable d).At e) :
    (naturalLine d).line ((cubeMap (CubeSub.close true)).apply parameter) =
      (representable (d+1)).restrict ((cubeMap (CubeSub.close true)).apply parameter) CubeSub.weaken := by
  induction parameter using Quot.ind with
  | mk sub =>
    change (Quot.mk _ ((connection d).thenDo ((CubeSub.close true).thenDo sub).lift) :
      (representable (d+1)).At (e+1)) = Quot.mk _ (((CubeSub.close true).thenDo sub).thenDo CubeSub.weaken)
    rw [← CubeSub.lift_compose, ← cube_compose]
    exact (Quot.sound ((i_one d).after sub.lift)).trans
      (congrArg (Quot.mk _) ((cube_compose _ _ _).trans
        ((congrArg (CubeSub.thenDo (CubeSub.close true)) (weaken_lift sub)).trans (cube_compose _ _ _).symm)))

variable {d : Nat} (A B : RussellCode.{u} d)
variable (path : (pathOfCodes A B).Member (genericCube d))

theorem sourceType : (naturalLine d).endType path.value false = path.value :=
  (congrArg path.value.reindex (sourceMap d)).trans path.value.reindex_identity

theorem targetType : (naturalLine d).endType path.value true = uaBase B :=
  (congrArg path.value.reindex (targetMap d)).trans
    ((path.value.reindex_compose (cubeMap (CubeSub.close true)) (uaExterior d)).symm.trans
      (congrArg (fun type : RussellCode.{u} d => type.reindex (uaExterior d)) (codePath_end A B path true)))

/-- One jointly natural equivalence from P(i) to B, constructed by
    forward transport along P(i ∨ k). -/
def equivalence : RelativeEquivalence path.value (uaBase B) :=
  (naturalLine d).equivalenceAt path.value (sourceType A B path) (targetType A B path)

def boundaryInclude (side : Bool) :
    FamilyMap (if side then B else A).family.projection path.value.family.projection (cubeMap (CubeSub.close side)) :=
  path.value.family.realizedMap (cubeMap (CubeSub.close side)) (congrArg Fibrant.family (codePath_end A B path side))

private def boundaryLift (side : Bool) : (boundaryInclude A B path side).Lift :=
  path.value.family.realizedLift (cubeMap (CubeSub.close side)) (congrArg Fibrant.family (codePath_end A B path side))

private theorem literal_member {base context : Presheaf.{0}} {line : NaturalTypeLine base context}
    {ambient : Fibrant.{0,u} context} {side : Bool} {endpoint : Fibrant.{0,u} base}
    (agrees : line.endType ambient side = endpoint) {n : Nat} (member : endpoint.family.total.At n) :
    HEq ((line.includeEndpoint ambient side agrees).value.apply member).2 member.2 := by
  subst endpoint
  rfl

private theorem boundaryInclude_path (side : Bool) {e : Nat}
    (member : (if side then B else A).family.total.At e) :
    (boundaryInclude A B path side).value.apply member = (codePathInclude A B path side).value.apply member := by
  refine Sigma.ext ?_ ?_
  · exact ((boundaryInclude A B path side).over member).trans
      ((congrArg (fun map => map.apply member.1) (representableTypeLine_end d side).symm).trans
        ((codePathInclude A B path side).over member).symm)
  · exact (path.value.family.realizedMap_value _ _ member).trans
      (literal_member (typeLine_end A B path side) member).symm

private theorem source_embed {e : Nat} (member : path.value.family.total.At e) :
    ((naturalLine d).includeEndpoint path.value false (sourceType A B path)).value.apply member = member := by
  refine Sigma.ext ?_ (literal_member (sourceType A B path) member)
  exact (((naturalLine d).includeEndpoint path.value false (sourceType A B path)).over member).trans
    (congrArg (fun map => map.apply member.1) (sourceMap d))

abbrev projectTarget := (B.family.reindexFamilyMap (uaExterior d)).value

private theorem target_embed {e : Nat} (member : (uaBase B).family.total.At e) :
    ((naturalLine d).includeEndpoint path.value true (targetType A B path)).value.apply member =
      (boundaryInclude A B path true).value.apply ((projectTarget B).apply member) := by
  refine Sigma.ext ?_ ?_
  · exact (((naturalLine d).includeEndpoint path.value true (targetType A B path)).over member).trans
      ((congrArg (fun map => map.apply member.1) (targetMap d)).trans
        ((boundaryInclude A B path true).over ((projectTarget B).apply member)).symm)
  · exact (literal_member (targetType A B path) member).trans
      (path.value.family.realizedMap_value _ _ ((projectTarget B).apply member)).symm

private theorem dropEndpoint (side : Bool) :
    (cubeMap (CubeSub.close side : CubeSub (d+1) d)).thenMap (uaExterior d) = Map.identityMap (representable d) :=
  (cubeMap_compose CubeSub.weaken (CubeSub.close side)).symm.trans
    ((congrArg cubeMap (weaken_close d side)).trans (cubeMap_identity d))

private theorem projected_parameter (side : Bool) {e : Nat} (member : (if side then B else A).family.total.At e) :
    ((projectTarget B).apply ((equivalence A B path).forward.value.apply
      ((boundaryInclude A B path side).value.apply member))).1 = member.1 := by
  change (uaExterior d).apply (((equivalence A B path).forward.value.apply
    ((boundaryInclude A B path side).value.apply member)).1) = _
  exact (congrArg (uaExterior d).apply
    (((equivalence A B path).forward.over ((boundaryInclude A B path side).value.apply member)).trans
      ((boundaryInclude A B path side).over member))).trans
    (congrArg (fun map => map.apply member.1) (dropEndpoint side))

private theorem forward_congr {e : Nat} {first next : (representable (d+1)).At (e+1)}
    {source target : path.value.family.total.At e} (names : first = next) (members : source = target)
    (before : source.1 = (representable (d+1)).restrict first (CubeSub.close false))
    (after : target.1 = (representable (d+1)).restrict next (CubeSub.close false)) :
    path.value.kan.lineForward first source before = path.value.kan.lineForward next target after := by
  subst next target
  rfl

/-- The zero edge of the connection transport is exactly transport
    along P, with its source and target in the original endpoint code
    presentations. -/
theorem forward_on_left {e : Nat} (member : A.family.total.At e) :
    (projectTarget B).apply ((equivalence A B path).forward.value.apply
      ((boundaryInclude A B path false).value.apply member)) =
      (pathToEquivalence A B path).forward.value.apply member := by
  let embedded := (boundaryInclude A B path false).value.apply member
  let moved := (equivalence A B path).forward.value.apply embedded
  let direct := (pathToEquivalence A B path).forward.value.apply member
  apply (boundaryLift A B path true).ext
  · exact (projected_parameter A B path false member).trans ((pathToEquivalence A B path).forward.over member).symm
  · refine (target_embed A B path moved).symm.trans ?_
    refine ((naturalLine d).equivalenceAt_transport path.value (sourceType A B path) (targetType A B path) embedded).trans ?_
    have names := (congrArg (naturalLine d).line ((boundaryInclude A B path false).over member)).trans (on_left member.1)
    have terms := (source_embed A B path embedded).trans (boundaryInclude_path A B path false member)
    exact (forward_congr A B path names terms _ _).trans
      ((pathToEquivalence_transport A B path member).symm.trans (boundaryInclude_path A B path true direct).symm)

def constantForward {e : Nat} (member : B.family.total.At e) : B.family.total.At e :=
  B.kan.lineForward ((representable d).restrict member.1 CubeSub.weaken) member
    (restrict_weaken_close (representable d) member.1 false).symm

private theorem constantForward_parameter {e : Nat} (member : B.family.total.At e) :
    (constantForward B member).1 = member.1 :=
  (B.kan.lineForward_at _ _ _).trans (restrict_weaken_close (representable d) member.1 true)

/-- The one edge is literally the selected transport along constant B. -/
theorem forward_on_right {e : Nat} (member : B.family.total.At e) :
    (projectTarget B).apply ((equivalence A B path).forward.value.apply
      ((boundaryInclude A B path true).value.apply member)) = constantForward B member := by
  let includeRight := boundaryInclude A B path true
  let embedded := includeRight.value.apply member
  let moved := (equivalence A B path).forward.value.apply embedded
  let const := (representable d).restrict member.1 CubeSub.weaken
  apply (boundaryLift A B path true).ext
  · exact (projected_parameter A B path true member).trans (constantForward_parameter B member).symm
  · refine (target_embed A B path moved).symm.trans ?_
    refine ((naturalLine d).equivalenceAt_transport path.value (sourceType A B path) (targetType A B path) embedded).trans ?_
    have names : (naturalLine d).line embedded.1 = (cubeMap (CubeSub.close true)).apply const :=
      (congrArg (naturalLine d).line (includeRight.over member)).trans
        ((on_right member.1).trans ((cubeMap (CubeSub.close true)).natural member.1 CubeSub.weaken))
    let named := (restrict_weaken_close (representable d) member.1 false).symm
    have after : embedded.1 = (representable (d+1)).restrict ((cubeMap (CubeSub.close true)).apply const)
        (CubeSub.close false) :=
      (includeRight.over member).trans
        ((congrArg (cubeMap (CubeSub.close true)).apply named).trans
          (((cubeMap (CubeSub.close true)).natural const (CubeSub.close false)).symm))
    have preserves : includeRight.Preserves B.kan path.value.kan :=
      path.value.realized_preserves (cubeMap (CubeSub.close true)) (codePath_end A B path true).symm
    exact (forward_congr A B path names (source_embed A B path embedded) _ after).trans
      ((FamilyMap.Preserves.lineForward includeRight preserves const member named after).symm)

/-- The constant-code filler gives the exact endpoints relating selected
    constant transport to the identity input. -/
def constantForwardPath {e : Nat} (member : B.family.total.At e) : B.family.total.At (e+1) :=
  B.kan.lineForwardFill ((representable d).restrict member.1 CubeSub.weaken) member
    (restrict_weaken_close (representable d) member.1 false).symm

theorem constantForwardPath_lower {e : Nat} (member : B.family.total.At e) :
    B.family.total.restrict (constantForwardPath B member) (CubeSub.close false) = member :=
  B.kan.lineForwardFill_lower _ _ _

theorem constantForwardPath_upper {e : Nat} (member : B.family.total.At e) :
    B.family.total.restrict (constantForwardPath B member) (CubeSub.close true) = constantForward B member :=
  B.kan.lineForwardFill_upper _ _ _


theorem constantForwardPath_at {e : Nat} (member : B.family.total.At e) :
    (constantForwardPath B member).1 = (representable d).restrict member.1 CubeSub.weaken :=
  B.kan.lineForwardFill_at _ _ _

theorem constantForwardPath_natural {e f : Nat} (member : B.family.total.At e) (sub : CubeSub e f) :
    B.family.total.restrict (constantForwardPath B member) sub.lift =
      constantForwardPath B (B.family.total.restrict member sub) := by
  let constant := (representable d).restrict member.1 CubeSub.weaken
  let memberAt : member.1 = (representable d).restrict constant (CubeSub.close false) :=
    (restrict_weaken_close (representable d) member.1 false).symm
  let after := B.family.total.restrict member sub
  have localAt : after.1 = (representable d).restrict ((representable d).restrict constant sub.lift)
      (CubeSub.close false) :=
    (congrArg (fun name => (representable d).restrict name sub) memberAt).trans
      (Box.end_restrict constant sub false)
  exact (B.kan.lineForwardFill_natural constant member memberAt sub localAt).trans
    (B.kan.lineForwardFill_congr (restrict_weaken_lift (representable d) member.1 sub) after localAt _)


end JoinLine

namespace JoinSquare

/-- The square adds a homotopy coordinate j. Input transport P(i ∨ k)
    varies in i and is constant in j. -/
def line (d : Nat) : NaturalTypeLine (representable ((d+1)+1)) (representable (d+1)) where
  line parameter := (JoinLine.naturalLine d).line ((uaExterior (d+1)).apply parameter)
  natural parameter sub := ((JoinLine.naturalLine d).natural ((uaExterior (d+1)).apply parameter) sub).trans
    (congrArg (JoinLine.naturalLine d).line ((uaExterior (d+1)).natural parameter sub))

theorem endMap (d : Nat) (side : Bool) :
    (line d).endMap side = (uaExterior (d+1)).thenMap ((JoinLine.naturalLine d).endMap side) :=
  Map.equal_of_apply_eq (fun _ => rfl)

variable {d : Nat} (A B : RussellCode.{u} d)
variable (path : (pathOfCodes A B).Member (genericCube d))

abbrev source := path.value.reindex (uaExterior (d+1))
abbrev target := (uaBase B).reindex (uaExterior (d+1))

theorem source_eq : (line d).endType path.value false = source A B path :=
  (congrArg path.value.reindex (endMap d false)).trans
    ((path.value.reindex_compose ((JoinLine.naturalLine d).endMap false) (uaExterior (d+1))).symm.trans
      (congrArg (fun code : RussellCode.{u} (d+1) => code.reindex (uaExterior (d+1))) (JoinLine.sourceType A B path)))

theorem target_eq : (line d).endType path.value true = target B :=
  (congrArg path.value.reindex (endMap d true)).trans
    ((path.value.reindex_compose ((JoinLine.naturalLine d).endMap true) (uaExterior (d+1))).symm.trans
      (congrArg (fun code : RussellCode.{u} (d+1) => code.reindex (uaExterior (d+1))) (JoinLine.targetType A B path)))

def equivalence : RelativeEquivalence (source A B path) (target B) :=
  (line d).equivalenceAt path.value (source_eq A B path) (target_eq A B path)

/-- The three declared faces are i=0, i=1 and j=1. -/
abbrev extent (d : Nat) : Extent ((d+1)+1) :=
  ((uaExtent d).pull CubeSub.weaken).union (Extent.newest (d+1) true)

def test (d : Nat) : (extent d).asFace.Test :=
  (extent d).faceTest (fun sub =>
    @instDecidableOr _ _
      (@instDecidableOr _ _ (Extent.newestDecidable false (exteriorMap sub))
        (Extent.newestDecidable true (exteriorMap sub))) (Extent.newestDecidable true sub))

theorem squareAllowed (d : Nat) : Cofibrations.original.allows (extent d) :=
  Cofibrations.original.union
    (Cofibrations.original.pull
      (Cofibrations.original.union (Extent.newest_allowed d false) (Extent.newest_allowed d true))
      CubeSub.weaken)
    (Extent.newest_allowed (d+1) true)

def glueInput : DisplayedGlueInput.{u} (representable ((d+1)+1)) where
  face := (extent d).asFace
  base := target B
  part := RelativeEquivalence.partType (source := source A B path) (extent d).asFace
  forward := (equivalence A B path).restrictedForward (extent d).asFace
  over := (equivalence A B path).restrictedForward_over (extent d).asFace
  test := test d
  presented := (extent d).original_presentation (squareAllowed d)

abbrev fibreExtension :
    Data.FibreExtension (data := (glueInput A B path).glueData) (cof := Cofibrations.original) :=
  (equivalence A B path).restrictedExtension (extent d).asFace

def code : RussellCode.{u} ((d+1)+1) :=
  (glueInput A B path).normalizedGlueCode (fibreExtension A B path)

private def chart {e : Nat} (name : CubeSub ((d+1)+1) e)
    (fits : ∀ {f : Nat} (sub : CubeSub e f), (extent d).holds (name.thenDo sub)) :
    Map (representable e) (extent d).asFace.context where
  apply parameter := ⟨(cubeMap name).apply parameter, by
    induction parameter using Quot.ind with
    | mk sub => exact fits sub⟩
  natural parameter sub := Subtype.ext ((cubeMap name).natural parameter sub)

private theorem code_on {e : Nat} (name : CubeSub ((d+1)+1) e)
    (fits : ∀ {f : Nat} (sub : CubeSub e f), (extent d).holds (name.thenDo sub)) :
    russellUniverse.restrict (code A B path) name = (source A B path).reindex (cubeMap name) := by
  let raw := glueInput A B path
  let body := code A B path
  let side := chart name fits
  have bound : side.thenMap raw.includeFace = cubeMap name := Map.equal_of_apply_eq (fun _ => rfl)
  change body.reindex (cubeMap name) = _
  exact (congrArg body.reindex bound.symm).trans ((body.reindex_compose raw.includeFace side).symm.trans
    ((congrArg (fun type : Fibrant.{0,u} (extent d).asFace.context => type.reindex side)
      (raw.normalizedGlueCode_reindex_face (fibreExtension A B path))).trans
      (((source A B path).reindex_compose raw.includeFace side).trans
        (congrArg (source A B path).reindex bound))))

private theorem source_j (side : Bool) :
    (source A B path).reindex (cubeMap (CubeSub.close side)) = path.value := by
  have drop : (cubeMap (CubeSub.close side : CubeSub ((d+1)+1) (d+1))).thenMap (uaExterior (d+1)) =
      Map.identityMap (representable (d+1)) :=
    (cubeMap_compose CubeSub.weaken (CubeSub.close side)).symm.trans
      ((congrArg cubeMap (weaken_close (d+1) side)).trans (cubeMap_identity (d+1)))
  exact (path.value.reindex_compose (uaExterior (d+1)) (cubeMap (CubeSub.close side))).trans
    ((congrArg path.value.reindex drop).trans path.value.reindex_identity)

/-- The final homotopy face is the original code line P, with its
    literal displayed fibres and its selected composition. -/
theorem code_top : russellUniverse.restrict (code A B path) (CubeSub.close true) = path.value :=
  (code_on A B path (CubeSub.close true) (fun sub =>
    Or.inr ((Extent.newest (d+1) true).stable (Extent.newest_close_active (d+1) true) sub))).trans
      (source_j A B path true)

private theorem sideFits (side : Bool) {e : Nat} (sub : CubeSub (d+1) e) :
    (extent d).holds (((CubeSub.close side : CubeSub (d+1) d).lift).thenDo sub) := by
  have active : (Extent.newest d side).holds
      (exteriorMap (((CubeSub.close side : CubeSub (d+1) d).lift).thenDo sub)) := by
    cases side <;> rfl
  cases side
  · exact Or.inl (Or.inl active)
  · exact Or.inl (Or.inr active)

/-- Both endpoint faces of P remain the original endpoint codes
    constantly in the homotopy coordinate. -/
theorem code_i (side : Bool) :
    russellUniverse.restrict (code A B path) ((CubeSub.close side : CubeSub (d+1) d).lift) =
      (if side then B else A).reindex (uaExterior d) := by
  let constant := if side then B else A
  let cut : CubeSub ((d+1)+1) (d+1) := (CubeSub.close side : CubeSub (d+1) d).lift
  have drop : (cubeMap cut).thenMap (uaExterior (d+1)) =
      (uaExterior d).thenMap (cubeMap (CubeSub.close side)) := by
    exact (cubeMap_compose CubeSub.weaken cut).symm.trans
      ((congrArg cubeMap (weaken_lift (CubeSub.close side : CubeSub (d+1) d))).trans
        (cubeMap_compose (CubeSub.close side) CubeSub.weaken))
  refine (code_on A B path cut (sideFits side)).trans ?_
  exact (path.value.reindex_compose (uaExterior (d+1)) (cubeMap cut)).trans
    ((congrArg path.value.reindex drop).trans
      ((path.value.reindex_compose (cubeMap (CubeSub.close side)) (uaExterior d)).symm.trans
        (congrArg (fun type : RussellCode.{u} d => type.reindex (uaExterior d)) (codePath_end A B path side))))

private theorem constant_end (family : RussellCode.{u} d) (side : Bool) :
    (family.reindex (uaExterior d)).reindex (cubeMap (CubeSub.close side)) = family := by
  have drop : (cubeMap (CubeSub.close side : CubeSub (d+1) d)).thenMap (uaExterior d) =
      Map.identityMap (representable d) :=
    (cubeMap_compose CubeSub.weaken (CubeSub.close side)).symm.trans
      ((congrArg cubeMap (weaken_close d side)).trans (cubeMap_identity d))
  exact (family.reindex_compose (uaExterior d) (cubeMap (CubeSub.close side))).trans
    ((congrArg family.reindex drop).trans family.reindex_identity)

theorem bottom_endpoint (side : Bool) :
    russellUniverse.restrict (russellUniverse.restrict (code A B path) (CubeSub.close false)) (CubeSub.close side) =
      if side then B else A := by
  let family : RussellCode.{u} d := if side then B else A
  let code := code A B path
  refine (russellUniverse.compose code (CubeSub.close false) (CubeSub.close side)).trans ?_
  rw [← CubeSub.lift_close (CubeSub.close side) false]
  exact (russellUniverse.compose code (CubeSub.close side).lift (CubeSub.close false)).symm.trans
    ((congrArg (fun member => russellUniverse.restrict member (CubeSub.close false)) (code_i A B path side)).trans
      (constant_end family false))

/-- The initial edge of the three-face Glue square, retaining the exact
    endpoints of P. -/
def bottomPath : (pathOfCodes A B).Member (genericCube d) where
  value := russellUniverse.restrict (code A B path) (CubeSub.close false)
  atLine := rfl
  endpoint side := (bottom_endpoint A B path side).trans ((if side then B else A).classify_generic).symm

private def swappedPath : (pathOfCodes A B).Member
    ((representable d).restrict (genericCube d) CubeSub.weaken) where
  value := russellUniverse.restrict (code A B path) (SquareAxes.swapFresh d)
  atLine := rfl
  endpoint side := by
    let family : RussellCode.{u} d := if side then B else A
    refine (russellUniverse.compose (code A B path) (SquareAxes.swapFresh d) (CubeSub.close side)).trans ?_
    rw [SquareAxes.swap_close]
    exact (code_i A B path side).trans
      ((congrArg (fun member => russellUniverse.restrict member CubeSub.weaken) family.classify_generic.symm).trans
        (family.classify.natural (genericCube d) CubeSub.weaken))

private def namedPath (endpoint : (pathOfCodes A B).Member (genericCube d)) :
    Map (representable d) (pathOfCodes A B).displayed.total :=
  nameMap (⟨genericCube d, endpoint⟩ : (pathOfCodes A B).displayed.total.At d)

private theorem namedPath_over (endpoint : (pathOfCodes A B).Member (genericCube d))
    {e : Nat} (parameter : (representable d).At e) :
    ((namedPath A B endpoint).apply parameter).1 = parameter := by
  let data := pathOfCodes A B
  let initial : data.displayed.total.At d := ⟨genericCube d, endpoint⟩
  have names : (namedPath A B endpoint).thenMap data.displayed.projection = Map.identityMap (representable d) :=
    (nameMap_natural data.displayed.projection initial).trans (cubeMap_identity d)
  exact congrArg (fun map => map.apply parameter) names

def comparisonPathLine :
    PathLine (representable d) (pathOfCodes A B).displayed.projection :=
  PathLine.homogeneous (fun side => namedPath A B (if side then path else bottomPath A B path))
    (fun side parameter => namedPath_over A B (if side then path else bottomPath A B path) parameter)

/-- A genuine relative square of code paths. The homotopy and both
    original endpoints are represented in the existing path presheaf. -/
def pathComparison : (comparisonPathLine A B path).Member (genericCube d) where
  value := ⟨(representable d).restrict (genericCube d) CubeSub.weaken, swappedPath A B path⟩
  atLine := rfl
  endpoint side := by
    let first := (representable d).restrict (genericCube d) CubeSub.weaken
    let finish := if side then path else bottomPath A B path
    let value : (pathOfCodes A B).displayed.total.At (d+1) := ⟨first, swappedPath A B path⟩
    change (pathOfCodes A B).displayed.total.restrict value (CubeSub.close side) =
      (namedPath A B finish).apply (genericCube d)
    have atGeneric : (namedPath A B finish).apply (genericCube d) =
        (⟨genericCube d, finish⟩ : (pathOfCodes A B).displayed.total.At d) :=
      nameMap_generic (context := (pathOfCodes A B).displayed.total) ⟨genericCube d, finish⟩
    refine Eq.trans ?_ atGeneric.symm
    have position := restrict_weaken_close (representable d) (genericCube d) side
    refine Sigma.ext position (PathLine.Member.heq_value position ?_)
    change russellUniverse.restrict (russellUniverse.restrict (code A B path) (SquareAxes.swapFresh d))
      (CubeSub.close side).lift = finish.value
    refine (russellUniverse.compose (code A B path) (SquareAxes.swapFresh d) (CubeSub.close side).lift).trans ?_
    rw [SquareAxes.swap_close_lift]
    cases side
    · rfl
    · exact code_top A B path


end JoinSquare


end NatCubical.Glue.Sections.Russell
