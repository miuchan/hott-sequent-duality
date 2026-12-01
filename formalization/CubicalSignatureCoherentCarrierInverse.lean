import CubicalSignatureBrownMappingPathDenominators

namespace NatCubical.Glue.Sections.PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels.CoherentCarrierInverse

open BoundSides (CubeSub)
open BrownDenominators
open BrownMappingPaths
open BrownMappingPathDenominators

universe m

variable {A B : Presheaf.{m}} (f : Map A B)

/-- A chosen cubical inverse, with the two genuine homotopies and
their natural triangle square. In the square the newest coordinate is
the path coordinate, and the next coordinate is the contraction time. -/
structure InverseData where
  map : Map B A
  source : CarrierHomotopy A A
  sourceLower : ∀ {d} (value : A.At d), A.restrict (source.line value) (CubeSub.close false) = map.apply (f.apply value)
  sourceUpper : ∀ {d} (value : A.At d), A.restrict (source.line value) (CubeSub.close true) = value
  target : CarrierHomotopy B B
  targetLower : ∀ {d} (value : B.At d), B.restrict (target.line value) (CubeSub.close false) = f.apply (map.apply value)
  targetUpper : ∀ {d} (value : B.At d), B.restrict (target.line value) (CubeSub.close true) = value
  triangle : ∀ {d}, A.At d → B.At ((d+1)+1)
  triangleNatural : ∀ {d e} (value : A.At d) (sub : CubeSub d e),
    B.restrict (triangle value) sub.lift.lift = triangle (A.restrict value sub)
  trianglePathLower : ∀ {d} (value : A.At d),
    B.restrict (triangle value) (CubeSub.close false) = f.apply (source.line value)
  trianglePathUpper : ∀ {d} (value : A.At d),
    B.restrict (triangle value) (CubeSub.close true) = B.restrict (f.apply value) CubeSub.weaken
  triangleTimeLower : ∀ {d} (value : A.At d),
    B.restrict (triangle value) (CubeSub.close false : CubeSub (d+1) d).lift = target.line (f.apply value)
  triangleTimeUpper : ∀ {d} (value : A.At d),
    B.restrict (triangle value) (CubeSub.close true : CubeSub (d+1) d).lift = B.restrict (f.apply value) CubeSub.weaken

private def constant (f : Map A B) : Map A (mappingCarrier f) where
  apply value := ⟨(value,B.restrict (f.apply value) CubeSub.weaken),restrict_weaken_close B _ false⟩
  natural value sub := Subtype.ext (Prod.ext rfl
    ((restrict_weaken_lift B (f.apply value) sub).trans
      (congrArg (fun point => B.restrict point CubeSub.weaken) (f.natural value sub))))

private theorem finish_constant {d : Nat} (value : A.At d) :
    (finish f).apply ((constant f).apply value) = f.apply value :=
  restrict_weaken_close B (f.apply value) true

/-- The symmetric connection, read along the second, rather than the
newest, closed coordinate. -/
private theorem diagonal_time_lower (d : Nat) :
    CubeEquivalent ((Connection.diagonal d).thenDo (CubeSub.close false : CubeSub (d+1) d).lift)
      ((CubeSub.close false : CubeSub (d+1) d).thenDo CubeSub.weaken) := by
  intro name valuation
  refine Fin.cases ?_ (fun _ => rfl) name
  change (valuation (0,true) && false) = false
  exact Bool.and_false _

/-- Opening the connection on the actual path starts with its constant
path and ends with the original path. The projected line is unchanged. -/
private def connecting {d : Nat} (point : (mappingCarrier f).At d) : (mappingCarrier f).At (d+1) where
  val := (A.restrict point.val.1 CubeSub.weaken, B.restrict point.val.2 (Connection.diagonal d))
  property := by
    change B.restrict (B.restrict point.val.2 (Connection.diagonal d)) (CubeSub.close false) =
      f.apply (A.restrict point.val.1 CubeSub.weaken)
    exact (B.compose point.val.2 (Connection.diagonal d) (CubeSub.close false)).trans
      ((B.congruent point.val.2 Connection.diagonal_lower).trans
        ((B.compose point.val.2 (CubeSub.close false) CubeSub.weaken).symm.trans
          ((congrArg (fun point => B.restrict point CubeSub.weaken) point.property).trans
            (f.natural point.val.1 CubeSub.weaken))))

private theorem connecting_finish {d : Nat} (point : (mappingCarrier f).At d) :
    (finish f).apply (connecting f point) = point.val.2 :=
  (B.compose point.val.2 (Connection.diagonal d) (CubeSub.close true)).trans
    ((B.congruent point.val.2 Connection.diagonal_upper).trans (B.identity point.val.2))

private theorem connecting_lower {d : Nat} (point : (mappingCarrier f).At d) :
    (mappingCarrier f).restrict (connecting f point) (CubeSub.close false) = (constant f).apply point.val.1 := by
  apply Subtype.ext
  apply Prod.ext
  · exact restrict_weaken_close A point.val.1 false
  · exact (B.compose point.val.2 (Connection.diagonal d) (CubeSub.close false).lift).trans
      ((B.congruent point.val.2 (diagonal_time_lower d)).trans
        ((B.compose point.val.2 (CubeSub.close false) CubeSub.weaken).symm.trans
          (congrArg (fun value => B.restrict value CubeSub.weaken) point.property)))

private theorem connecting_upper {d : Nat} (point : (mappingCarrier f).At d) :
    (mappingCarrier f).restrict (connecting f point) (CubeSub.close true) = point := by
  apply Subtype.ext
  exact Prod.ext (restrict_weaken_close A point.val.1 true)
    ((B.compose point.val.2 (Connection.diagonal d) (CubeSub.close true).lift).trans
      ((B.congruent point.val.2 Connection.diagonal_close_lift_upper).trans (B.identity point.val.2)))

private theorem connecting_natural {d e : Nat} (point : (mappingCarrier f).At d) (sub : CubeSub d e) :
    (mappingCarrier f).restrict (connecting f point) sub.lift =
      connecting f ((mappingCarrier f).restrict point sub) := by
  apply Subtype.ext
  apply Prod.ext
  · exact restrict_weaken_lift A point.val.1 sub
  · exact (B.compose point.val.2 (Connection.diagonal d) sub.lift.lift).trans
      ((congrArg (B.restrict point.val.2) (Connection.diagonal_lift sub)).trans
        (B.compose point.val.2 sub.lift (Connection.diagonal e)).symm)

section BaseInjection

variable {D E F : Presheaf.{m}} (initial : Map D E) (larger : Map D F) (into : Map E F)
  (agrees : ∀ {d} (value : D.At d), larger.apply value = into.apply (initial.apply value))

private def moveBaseBox {d : Nat} (box : Box initial d) : Box larger d where
  parameter := into.apply box.parameter
  extent := box.extent
  cap := box.cap
  side := box.side
  capAt := (agrees box.cap).trans ((congrArg into.apply box.capAt).trans
    (into.natural box.parameter (CubeSub.close false)).symm)
  sideAt sub visible := (agrees (box.side.value sub visible)).trans
    ((congrArg into.apply (box.sideAt sub visible)).trans (into.natural box.parameter sub.lift).symm)
  lower := box.lower

private theorem moveBaseBox_pull {d e : Nat} (box : Box initial d) (sub : CubeSub d e) :
    (moveBaseBox initial larger into agrees box).pull sub =
      moveBaseBox initial larger into agrees (box.pull sub) :=
  Box.ext_components (into.natural box.parameter sub.lift) rfl rfl fun _ _ _ => rfl

private def kanOfBaseInjection (inject : ∀ {d} {first next : E.At d}, into.apply first = into.apply next → first = next)
    (known : Kan Cofibrations.original larger) : Kan Cofibrations.original initial where
  compose box allowed := known.compose (moveBaseBox initial larger into agrees box) allowed
  atUpper box allowed := inject
    ((agrees _).symm.trans ((known.atUpper _ allowed).trans (into.natural box.parameter (CubeSub.close true))))
  natural box allowed sub := (known.natural _ allowed sub).trans
    (known.compose_equal (moveBaseBox_pull initial larger into agrees box sub) _ _)
  full box allowed visible := known.full (moveBaseBox initial larger into agrees box) allowed visible

end BaseInjection

section CarrierFibrancy

open BrownWellFoundedMatching
open BrownMappingPathFibration

private def pointCategory : SortCategory.{m,m} where
  Obj := PUnit
  Hom _ _ := PUnit
  id _ := PUnit.unit
  thenDo _ _ := PUnit.unit
  id_then _ := Subsingleton.elim _ _
  then_id _ := Subsingleton.elim _ _
  assoc _ _ _ := rfl

private def pointDiagram (X : Presheaf.{m}) : Diagram.{m,m,m} pointCategory where
  carrier _ := X
  arrow _ := Map.identityMap X
  identity _ := rfl
  compose _ _ _ := rfl

private def pointMap (map : Map A B) : DiagramMap (pointDiagram A) (pointDiagram B) :=
  ⟨fun _ => map,fun _ _ => rfl⟩

private def pointShape : BrownWellFoundedMatching.Shape (pointCategory : SortCategory.{m,m}) where
  Node := PUnit
  sort _ := PUnit.unit
  Edge _ _ := PEmpty
  arrow impossible := impossible.elim
  compose impossible _ := impossible.elim
  arrow_compose impossible _ := impossible.elim
  founded := ⟨fun _ => Acc.intro _ fun _ ⟨impossible⟩ => impossible.elim⟩

private theorem emptyMatch {X : Diagram.{m,m,m} pointCategory} {d : Nat}
    (first next : (matching pointShape X PUnit.unit).At d) : first = next :=
  Subtype.ext (funext fun _ => funext fun impossible => impossible.elim)

private def pointKan (X : Presheaf.{m}) (ambient : CarrierKan X) :
    Kan Cofibrations.original (matchingCone pointShape (pointDiagram X) PUnit.unit) :=
  kanOfBaseInjection _ (fibreData (Map.identityMap X)).baseOver
    (fibreData (Map.identityMap (matching pointShape (pointDiagram X) PUnit.unit))).baseOver
    (fun _ => rfl) (fun {_ _ _} _ => emptyMatch _ _) ambient

private abbrev pointRight (map : Map A B) := BrownWellFoundedMatching.relativeMatching pointShape (rightDiagram (pointMap map)) PUnit.unit

private def renameRightBase (map : Map A B) :
    Map B ((matchingMap pointShape (rightDiagram (pointMap map)) PUnit.unit).pullback
      (matchingCone pointShape (pointDiagram B) PUnit.unit)) where
  apply y := ⟨(y,⟨fun impossible => impossible.elim, fun impossible _ => impossible.elim⟩),emptyMatch _ _⟩
  natural _ _ := Subtype.ext (Prod.ext rfl (emptyMatch _ _))

private theorem pointRight_reads (map : Map A B) {d : Nat} (pair : (mappingCarrier map).At d) :
    (pointRight map).apply pair = (renameRightBase map).apply ((finish map).apply pair) :=
  Subtype.ext (Prod.ext rfl (emptyMatch _ _))

/-- The one-node matching chart recovers ordinary relative Kan for
the actual right endpoint from the fibrancy of both carrier objects. -/
def rightKanOfCarrierKan (map : Map A B) (source : CarrierKan A) (target : CarrierKan B) :
    Kan Cofibrations.original (finish map) :=
  kanOfBaseInjection (finish map) (pointRight map) (renameRightBase map) (pointRight_reads map)
    (fun {_ _ _} same => congrArg (fun cube => cube.val.1) same)
    (rightMatchingKan (pointMap map) pointShape PUnit.unit (pointKan A source) (pointKan B target))

end CarrierFibrancy

namespace InverseData

variable {f} (inverse : InverseData f)

/-- The centre is the actual selected inverse and counit path. -/
def centre : Map B (mappingCarrier f) where
  apply value := ⟨(inverse.map.apply value, inverse.target.line value),inverse.targetLower value⟩
  natural value sub := Subtype.ext (Prod.ext (inverse.map.natural value sub) (inverse.target.natural value sub))

theorem centre_section {d : Nat} (value : B.At d) :
    (finish f).apply (inverse.centre.apply value) = value :=
  inverse.targetUpper value

/-- The triangle supplies a line from the centre to each constant
path. Both sides are evaluated as the original carrier maps. -/
private def initialLine {d : Nat} (value : A.At d) : (mappingCarrier f).At (d+1) :=
  ⟨(inverse.source.line value,inverse.triangle value), inverse.trianglePathLower value⟩

private theorem initialLine_natural {d e : Nat} (value : A.At d) (sub : CubeSub d e) :
    (mappingCarrier f).restrict (inverse.initialLine value) sub.lift =
      inverse.initialLine (A.restrict value sub) :=
  Subtype.ext (Prod.ext (inverse.source.natural value sub) (inverse.triangleNatural value sub))

private theorem initialLine_lower {d : Nat} (value : A.At d) :
    (mappingCarrier f).restrict (inverse.initialLine value) (CubeSub.close false) =
      inverse.centre.apply (f.apply value) :=
  Subtype.ext (Prod.ext (inverse.sourceLower value) (inverse.triangleTimeLower value))

private theorem initialLine_upper {d : Nat} (value : A.At d) :
    (mappingCarrier f).restrict (inverse.initialLine value) (CubeSub.close true) =
      (constant f).apply value :=
  Subtype.ext (Prod.ext (inverse.sourceUpper value) (inverse.triangleTimeUpper value))

private def contractionFamily : PathLine (mappingCarrier f) (finish f) where
  line value := B.restrict ((finish f).apply value) CubeSub.weaken
  natural value sub :=
    (restrict_weaken_lift B ((finish f).apply value) sub).trans
      (congrArg (fun point => B.restrict point CubeSub.weaken) ((finish f).natural value sub))
  endpoint side := if side then Map.identityMap _ else (finish f).thenMap inverse.centre
  endpoint_at side value := by
    cases side
    · exact (inverse.centre_section ((finish f).apply value)).trans
        (restrict_weaken_close B ((finish f).apply value) false).symm
    · exact (restrict_weaken_close B ((finish f).apply value) true).symm

private def initialMember {d : Nat} (value : A.At d) :
    inverse.contractionFamily.Member ((constant f).apply value) where
  value := inverse.initialLine value
  atLine := (inverse.trianglePathUpper value).trans
    (congrArg (fun point => B.restrict point CubeSub.weaken) (finish_constant f value).symm)
  endpoint side := by
    cases side
    · exact (inverse.initialLine_lower value).trans
        (congrArg inverse.centre.apply (finish_constant f value).symm)
    · exact inverse.initialLine_upper value

private def contractBox {d : Nat} (point : (mappingCarrier f).At d) :
    Box inverse.contractionFamily.displayed.projection d :=
  Box.emptyLine (connecting f point) ⟨(constant f).apply point.val.1, inverse.initialMember point.val.1⟩
    (connecting_lower f point).symm

private theorem contractBox_restrict {d e : Nat} (point : (mappingCarrier f).At d) (sub : CubeSub d e) :
    (inverse.contractBox point).pull sub = inverse.contractBox ((mappingCarrier f).restrict point sub) := by
  apply Box.ext_components
  · exact connecting_natural f point sub
  · exact Extent.formula_pull .bottom sub
  · exact Sigma.ext ((constant f).natural point.val.1 sub)
      (PathLine.Member.heq_value ((constant f).natural point.val.1 sub) (inverse.initialLine_natural point.val.1 sub))
  · intro g further before after
    exact (Extent.empty_elim after).elim

variable (kan : Kan Cofibrations.original (finish f))

private def contractResult {d : Nat} (point : (mappingCarrier f).At d) :
    inverse.contractionFamily.Member (inverse.contractBox point).upper :=
  inverse.contractionFamily.composeMember (inverse.contractBox point) kan (Extent.empty_allowed d)

/-- Transport the constant-path contraction along the canonical
connection line. The result is a chosen contraction of each actual
homotopy fibre, natural under every signed cubical substitution. -/
def contractedFibres : ContractedFibres (finish f) where
  centre := inverse.centre
  sectionAt := inverse.centre_section
  line point := (inverse.contractResult kan point).value
  overLine point := (inverse.contractResult kan point).atLine.trans
    (congrArg inverse.contractionFamily.line (connecting_upper f point))
  lower point := (inverse.contractResult kan point).endpoint false |>.trans
    (congrArg (inverse.contractionFamily.endpoint false).apply (connecting_upper f point))
  upper point := (inverse.contractResult kan point).endpoint true |>.trans
    (congrArg (inverse.contractionFamily.endpoint true).apply (connecting_upper f point))
  natural := by
    intro d e point sub
    let pathKan := inverse.contractionFamily.kan kan
    have operation := (pathKan.natural (inverse.contractBox point) (Extent.empty_allowed d) sub).trans
      (pathKan.compose_equal (inverse.contractBox_restrict point sub) _ (Extent.empty_allowed e))
    exact congrArg (fun cube : inverse.contractionFamily.displayed.total.At e => cube.2.value) operation

/-- CCHM natural fibre extension for an actual coherent cubical
inverse, with no fibre extension assumed as input. -/
def extension : Data.FibreExtension (data := fibreData f) (cof := Cofibrations.original) :=
  readExtension f ((inverse.contractedFibres kan).toUniformFillers kan)

/-- Carrier fibrancy and the actual coherent inverse square yield the
natural homotopy-fibre extension of the original map. -/
def extensionOfFibrant (sourceKan : CarrierKan A) (targetKan : CarrierKan B) :
    Data.FibreExtension (data := fibreData f) (cof := Cofibrations.original) :=
  inverse.extension (rightKanOfCarrierKan f sourceKan targetKan)

section ReadInverse

variable (f) (fibres : ContractedFibres (finish f))

private def chosenInverse : Map B A :=
  fibres.centre.thenMap ((endpoint B false).pullbackProjection f)

private def chosenTarget : CarrierHomotopy B B where
  line y := (fibres.centre.apply y).val.2
  lineAt _ := rfl
  natural y sub :=
    congrArg (fun point : (mappingCarrier f).At _ => point.val.2) (fibres.centre.natural y sub)

private theorem expanded_natural {d e : Nat} (point : A.At d) (sub : CubeSub d e) :
    (mappingCarrier f).restrict (fibres.line ((constant f).apply point)) sub.lift =
      fibres.line ((constant f).apply (A.restrict point sub)) :=
  (fibres.natural ((constant f).apply point) sub).trans
    (congrArg fibres.line ((constant f).natural point sub))

private def chosenSource : CarrierHomotopy A A where
  line point := (fibres.line ((constant f).apply point)).val.1
  lineAt _ := rfl
  natural point sub := congrArg (fun pair : (mappingCarrier f).At _ => pair.val.1)
    (expanded_natural f fibres point sub)

/-- Reading a genuine contraction of homotopy fibres produces the
inverse and its explicit natural coherence square. -/
def ofContractedFibres : InverseData f where
  map := chosenInverse f fibres
  source := chosenSource f fibres
  sourceLower point := by
    have selected := (fibres.lower ((constant f).apply point)).trans
      (congrArg fibres.centre.apply (finish_constant f point))
    exact congrArg (fun pair : (mappingCarrier f).At _ => pair.val.1) selected
  sourceUpper point :=
    congrArg (fun pair : (mappingCarrier f).At _ => pair.val.1) (fibres.upper ((constant f).apply point))
  target := chosenTarget f fibres
  targetLower y := (fibres.centre.apply y).property
  targetUpper y := fibres.sectionAt y
  triangle point := (fibres.line ((constant f).apply point)).val.2
  triangleNatural point sub :=
    congrArg (fun pair : (mappingCarrier f).At _ => pair.val.2) (expanded_natural f fibres point sub)
  trianglePathLower point := (fibres.line ((constant f).apply point)).property
  trianglePathUpper point := (fibres.overLine ((constant f).apply point)).trans
    (congrArg (fun value => B.restrict value CubeSub.weaken) (finish_constant f point))
  triangleTimeLower point := by
    have selected := (fibres.lower ((constant f).apply point)).trans
      (congrArg fibres.centre.apply (finish_constant f point))
    exact congrArg (fun pair : (mappingCarrier f).At _ => pair.val.2) selected
  triangleTimeUpper point :=
    congrArg (fun pair : (mappingCarrier f).At _ => pair.val.2) (fibres.upper ((constant f).apply point))

end ReadInverse

variable (f) in
def ofExtension (extension : Data.FibreExtension (data := fibreData f) (cof := Cofibrations.original)) : InverseData f :=
  ofContractedFibres f (rightUniform f extension).contractedFibres

variable (f) in
/-- On fibrant carriers, the chosen inverse with its natural square
and natural extension of the actual homotopy fibres are equivalent
existence conditions. -/
theorem extension_iff_coherentInverse (sourceKan : CarrierKan A) (targetKan : CarrierKan B) :
    Nonempty (Data.FibreExtension (data := fibreData f) (cof := Cofibrations.original)) ↔ Nonempty (InverseData f) :=
  ⟨fun ⟨extension⟩ => ⟨ofExtension f extension⟩, fun ⟨inverse⟩ => ⟨inverse.extensionOfFibrant sourceKan targetKan⟩⟩

end InverseData

section StrictModels

open Signature LedgerIteration ConstructorCharts ScheduledTarget
open DeclarativeRaw.Named (Names)
open RoofLocalization (Model Strict)
open ComponentRoofNerves (CoversRows)
open GuardedRoofComposition (Denominator)

variable {J : SortCategory.{m,m}} {S : DirectedStages.{m}} {C : DiagramChain.{m,m,m,m} S J}
  {SortLabel VarLabel Token Root Label : Type m} {sorts : Names SortLabel J.Obj} {sortEq : DecidableEq J.Obj}
  {table : Table SortLabel VarLabel Token Root Label} {header : Table.Checked sorts table}
  {body : Body (J := J) table} {I : Type m} {parts : I → Prefix (C := C) header body}
  (covers : Cover header body parts)

set_option hygiene false in
local notation "Models" => Model covers sortEq

variable {source target : Models} (checked : CheckedPathRows covers target)
  (arrow : Strict covers source target)
  (sourceKan : ∀ sort, CarrierKan (source.carrier.carrier sort))
  (targetKan : ∀ sort, CarrierKan (target.carrier.carrier sort))

include sourceKan targetKan

/-- On fibrant carrier objects the actual strict right leg is guarded
exactly when the original carrier maps give coherent inverse data and
the right leg covers admitted constructor rows. -/
theorem strictRightDenominator_iff_coherentInverse :
    Denominator covers (checked.value covers arrow) ↔
      (∀ sort, Nonempty (InverseData (arrow.carrier.component sort))) ∧ CoversRows covers (checked.value covers arrow) := by
  refine (strictRightDenominator_iff covers checked arrow).trans ?_
  constructor
  · rintro ⟨fibre,rows⟩
    exact ⟨fun sort => (InverseData.extension_iff_coherentInverse _
      (sourceKan sort) (targetKan sort)).mp (fibre sort), rows⟩
  · rintro ⟨inverse,rows⟩
    exact ⟨fun sort => (InverseData.extension_iff_coherentInverse _
      (sourceKan sort) (targetKan sort)).mpr (inverse sort), rows⟩

/-- Coherent inverse data and admitted-row coverage on the original
arrow suffice on the exact mapping-path factor of that arrow. -/
theorem strictRightDenominatorOfCoherentInverse
    (inverse : ∀ sort, InverseData (arrow.carrier.component sort))
    (rows : CoversRows covers arrow) : Denominator covers (checked.value covers arrow) :=
  strictRightDenominator covers checked arrow
    (fun sort => (inverse sort).extensionOfFibrant (sourceKan sort) (targetKan sort)) rows

universe u v

/-- Coherent carrier inverses and actual row coverage suffice for
inversion under every functor that inverts the guarded denominators. -/
noncomputable def strictInverseInOfCoherentCarrier
    {E : SortCategory.{u,v}} (F : RoofLocalization.Functor (RoofLocalization.strictCategory covers sortEq) E)
    (inverts : ∀ {a b : Models} (map : Strict covers a b),
      Denominator covers map → RoofLocalization.Inverse (F.map map))
    (charts : ∀ sort, BrownWellFoundedMatching.RootedChart J sort)
    (matchingKan : ∀ sort (node : (charts sort).shape.Node),
      Kan Cofibrations.original (BrownWellFoundedMatching.matchingCone (charts sort).shape target.carrier node))
    (inverse : ∀ sort, InverseData (arrow.carrier.component sort))
    (rows : CoversRows covers arrow) : RoofLocalization.Inverse (F.map arrow) :=
  inverseInOfRightDenominator covers checked arrow F inverts charts matchingKan
    (strictRightDenominatorOfCoherentInverse covers checked arrow sourceKan targetKan inverse rows)

end StrictModels

end NatCubical.Glue.Sections.PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels.CoherentCarrierInverse
