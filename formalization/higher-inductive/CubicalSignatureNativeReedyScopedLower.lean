import CubicalSignatureRootedScopedRequest
import CubicalSignatureNativeReedyAugmentedProfile

namespace NatCubical.Glue.Sections.SignatureNativeReedyScopedLower

open BoundSides (CubeSub)
open PrincipalMatching (SortCategory Diagram DiagramMap)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels
open BrownDiagramMatching (Shape)
open BrownOutgoingMatchingKan (Assoc)
open BrownBoundaryAnchor (Route at_anchor)
open BrownMappingPaths (paths endpoint relativeLower pathDiagram applyPaths)
open SignatureNativeRelativeReedyReplacement
  (Prefix builtShape builtProfiles builtTotals builtProjection builtRelativeKan actualMatching predecessorValues)
open SignatureNativeReedyAugmentedProfile
  (Case space forget augment augment_forget read read_over read_comp augment_read change change_forget change_read augment_change)
open SignatureRootedScopedRequest (below arrow route_eq)
open SignatureScopedInverseLift (Table)

universe u

noncomputable section

variable {J : SortCategory.{u+1,u+1}} {shape : Shape J}
  {original arities : Diagram.{u+1,u+1,u+1} J} {index : DiagramMap original arities}
  {rank : Nat} (raw : Prefix shape original arities index rank) (assoc : Assoc shape)
  (bound : ∀ i, shape.rank i < rank) (cut : Nat)
  (thin : ∀ {j k : shape.Node}, Subsingleton (shape.Edge j k))
  (i : shape.Node) (interior : cut ≤ shape.rank i) (kind : Case raw assoc bound cut i)

local notation "Z" => builtShape raw bound
local notation "Project" => builtProjection raw
local notation "Q" => space raw assoc bound cut i kind
local notation "Forget" => forget raw assoc bound cut i kind

variable {d : Nat} (extent : Extent d) (ok : Cofibrations.original.allows extent)
  (rootSeed : ((endpoint (space raw assoc bound cut i kind) false).pullback (augment raw assoc bound cut i kind)).At d)
  (wall : Partial (paths (raw.entry i (bound i)).total) extent)
  (fits : CubeLifting.OnCube (relativeLower (augment raw assoc bound cut i kind)) rootSeed wall)

abbrev rootProfileSeed : ((BrownRelativeLimitKan.requests Project).carrier ((Z).sort i)).At d :=
  ⟨(rootSeed.val.1, (Forget).apply rootSeed.val.2),
    (((Forget).natural rootSeed.val.2 (CubeSub.close false)).trans
      (congrArg (Forget).apply rootSeed.property)).trans
      (congrArg (fun map => map.apply rootSeed.val.1) (augment_forget raw assoc bound cut i kind))⟩

include fits in
theorem rootProfileFits : CubeLifting.OnCube ((BrownRelativeLimitKan.lower Project).component ((Z).sort i))
    (rootProfileSeed raw assoc bound cut i kind rootSeed) wall := by
  intro e sub active
  apply Subtype.ext
  refine Prod.ext (congrArg (fun value => value.val.1) (fits sub active)) ?_
  exact (congrArg (fun move => move.apply (wall.value sub active)) (augment_forget raw assoc bound cut i kind)).symm.trans
    ((congrArg (Forget).apply (congrArg (fun point => point.val.2) (fits sub active))).trans
      (((Forget).natural rootSeed.val.2 sub.lift)).symm)

private abbrev request := SignatureRootedScopedRequest.request Z (@thin) Project i extent ok (rootProfileSeed raw assoc bound cut i kind rootSeed)
  wall (rootProfileFits raw assoc bound cut i kind extent rootSeed wall fits)

private def fixedEdge (j : shape.Node) (seen : (below (builtShape raw bound) i).holds j) (hit : shape.rank j < cut) : shape.Edge i j :=
  match Classical.choice seen with
  | .here => False.elim ((Nat.not_lt_of_ge interior) hit)
  | .there edge => edge

include thin in
private theorem fixedArrow (j : shape.Node) (seen : (below (builtShape raw bound) i).holds j) (hit : shape.rank j < cut) :
    arrow Z seen = (Z).arrow (fixedEdge raw bound cut i interior j seen hit) :=
  congrArg Route.arrow (route_eq Z (@thin) (Classical.choice seen) (Route.there (fixedEdge raw bound cut i interior j seen hit)))

section AtBoundary

variable (j : shape.Node) (seen : (below (builtShape raw bound) i).holds j) (hit : shape.rank j < cut)

private abbrev boundaryRead : Map (space raw assoc bound cut i kind) (raw.entry j (bound j)).total :=
  SignatureNativeReedyAugmentedProfile.read raw assoc bound cut kind (fixedEdge raw bound cut i interior j seen hit) hit

private abbrev boundaryPath := (boundaryRead raw assoc bound cut i interior kind j seen hit).apply rootSeed.val.2

include thin in
private theorem boundary_cap : (raw.entry j (bound j)).total.restrict (boundaryPath raw assoc bound cut i interior kind rootSeed j seen hit)
    (CubeSub.close false) = ((request raw assoc bound cut (@thin) i kind extent ok rootSeed wall fits).base j seen).val.1 :=
  ((boundaryRead raw assoc bound cut i interior kind j seen hit).natural rootSeed.val.2 (CubeSub.close false)).trans
    ((congrArg (boundaryRead raw assoc bound cut i interior kind j seen hit).apply rootSeed.property).trans
      ((congrArg (fun map => map.apply rootSeed.val.1) (augment_read raw assoc bound cut kind (fixedEdge raw bound cut i interior j seen hit) hit)).trans
        (congrArg (fun move => ((BrownRelativeLimitKan.requests Project).arrow move).apply
          (rootProfileSeed raw assoc bound cut i kind rootSeed) |>.val.1) (fixedArrow raw bound cut (@thin) i interior j seen hit).symm)))

include thin in
private theorem boundary_profile : (raw.entry j (bound j)).over.apply (boundaryPath raw assoc bound cut i interior kind rootSeed j seen hit) =
    ((request raw assoc bound cut (@thin) i kind extent ok rootSeed wall fits).base j seen).val.2 :=
  (congrArg (fun map => map.apply rootSeed.val.2) (read_over raw assoc bound cut kind (fixedEdge raw bound cut i interior j seen hit) hit)).trans
    (congrArg (fun move => ((BrownRelativeLimitKan.requests Project).arrow move).apply
      (rootProfileSeed raw assoc bound cut i kind rootSeed) |>.val.2) (fixedArrow raw bound cut (@thin) i interior j seen hit).symm)

include thin fits in
private theorem boundary_wall {e : Nat} (sub : CubeSub d e) (active : extent.holds sub) :
    (raw.entry j (bound j)).total.restrict (boundaryPath raw assoc bound cut i interior kind rootSeed j seen hit) sub.lift =
      ((request raw assoc bound cut (@thin) i kind extent ok rootSeed wall fits).wall j seen).value sub active :=
  ((boundaryRead raw assoc bound cut i interior kind j seen hit).natural rootSeed.val.2 sub.lift).trans
    ((congrArg (boundaryRead raw assoc bound cut i interior kind j seen hit).apply (congrArg (fun point => point.val.2) (fits sub active)).symm).trans
      ((congrArg (fun map => map.apply (wall.value sub active)) (augment_read raw assoc bound cut kind (fixedEdge raw bound cut i interior j seen hit) hit)).trans
        (congrArg (fun move => ((pathDiagram (builtTotals raw)).arrow (a := (Z).sort i) (b := (Z).sort j) move).apply (wall.value sub active))
          (fixedArrow raw bound cut (@thin) i interior j seen hit).symm)))

end AtBoundary

/-- The largest fixed predecessor, encoded in the augmented parameter,
    supplies actual compatible whole paths at all retained vertices. -/
def initial : Table (request raw assoc bound cut (@thin) i kind extent ok rootSeed wall fits) cut where
  point j seen hit := ⟨boundaryPath raw assoc bound cut i interior kind rootSeed j seen hit,
    Subtype.ext (Prod.ext (boundary_cap raw assoc bound cut (@thin) i interior kind extent ok rootSeed wall fits j seen hit)
      (boundary_profile raw assoc bound cut (@thin) i interior kind extent ok rootSeed wall fits j seen hit)),
    boundary_wall raw assoc bound cut (@thin) i interior kind extent ok rootSeed wall fits j seen hit⟩
  natural {j k} edge here there hit next :=
    (congrArg (fun map => map.apply rootSeed.val.2)
      (read_comp raw assoc bound cut kind (fixedEdge raw bound cut i interior j here hit) edge hit next)).trans
      (congrArg (fun incoming => (SignatureNativeReedyAugmentedProfile.read raw assoc bound cut kind incoming next).apply rootSeed.val.2)
        (@Subsingleton.elim _ (@thin i k) (shape.compose (fixedEdge raw bound cut i interior j here hit) edge)
          (fixedEdge raw bound cut i interior k there next)))

variable (operations : ∀ j, cut ≤ shape.rank j → Kan Cofibrations.original (actualMatching raw j (bound j)))
  (extra : Nat) (enough : shape.rank i < cut+extra)

private abbrev localLifts (j : shape.Node) (later : cut ≤ shape.rank j) :=
  BrownRelativeLimitKan.matchingLowerUniform Project Z j (builtRelativeKan raw bound j (operations j later))

local notation "Local" => localLifts raw bound cut operations
local notation "Initial" => initial raw assoc bound cut (@thin) i interior kind extent ok rootSeed wall fits

/-- Solve the complete lower-path lifting problem using the same
    original interior matching operations and the actual held boundary
    paths, without preserving arbitrary boundary Kan choices. -/
def fill : CubeLifting.Fill ((BrownRelativeLimitKan.lower Project).component ((Z).sort i))
    (rootProfileSeed raw assoc bound cut i kind rootSeed) wall :=
  SignatureRootedScopedRequest.fillRoot Z (@thin) Project i extent ok (rootProfileSeed raw assoc bound cut i kind rootSeed)
    wall (rootProfileFits raw assoc bound cut i kind extent rootSeed wall fits)
    Local Initial extra enough

local notation "Result" => fill raw assoc bound cut (@thin) i interior kind extent ok rootSeed wall fits operations extra enough

theorem fill_boundary {j : shape.Node} (edge : shape.Edge i j) (hit : shape.rank j < cut) :
    (raw.move edge (bound i) (bound j)).apply (Result).value =
      (SignatureNativeReedyAugmentedProfile.read raw assoc bound cut kind edge hit).apply rootSeed.val.2 := by
  let visible : (below Z i).holds j := ⟨Route.there edge⟩
  let there : shape.rank j < cut+extra := Nat.lt_trans (shape.descends edge) enough
  let aggregate := SignatureScopedInverseLift.solve Initial Local extra
  have track := aggregate.natural edge (SignatureRootedScopedRequest.enters Z i) visible enough there
  have fixed := SignatureScopedInverseLift.solve_kept Initial Local extra j visible hit
  refine track.trans ((congrArg SignatureScopedInverseLift.Point.value fixed).trans ?_)
  exact congrArg (fun move => (SignatureNativeReedyAugmentedProfile.read raw assoc bound cut kind move hit).apply rootSeed.val.2)
    (@Subsingleton.elim _ (@thin i j) (fixedEdge raw bound cut i interior j visible hit) edge)

include interior in
private theorem augmented_ext {e : Nat} {param : (space raw assoc bound cut i kind).At e} {value : (raw.entry i (bound i)).total.At e}
    (profile : (raw.entry i (bound i)).over.apply value = (Forget).apply param)
    (boundary : ∀ {j : shape.Node} (edge : shape.Edge i j) (hit : shape.rank j < cut),
      (raw.move edge (bound i) (bound j)).apply value =
        (SignatureNativeReedyAugmentedProfile.read raw assoc bound cut kind edge hit).apply param) :
    (augment raw assoc bound cut i kind).apply value = param := by
  cases kind with
  | kept hit => exact (Nat.not_lt_of_ge interior hit).elim
  | absent _ => exact profile
  | anchored cone =>
    apply Subtype.ext
    refine Prod.ext profile ?_
    exact (boundary cone.anchor.2 cone.present).trans (at_anchor cone (predecessorValues raw) param.val.2)

/-- The rank solver recovers the entire augmented parameter, including
    the exact original anchor cube as well as its exterior profile. -/
def fillAugmented : CubeLifting.Fill (relativeLower (augment raw assoc bound cut i kind)) rootSeed wall where
  value := (Result).value
  over := Subtype.ext (Prod.ext (congrArg (fun value => value.val.1) (Result).over)
    (augmented_ext raw assoc bound cut i interior kind
      (congrArg (fun value => value.val.2) (Result).over)
      (fill_boundary raw assoc bound cut (@thin) i interior kind extent ok rootSeed wall fits operations extra enough)))
  agrees := (Result).agrees

section Substitution

private abbrev augmentedRequest := (endpoint (space raw assoc bound cut i kind) false).pullback (augment raw assoc bound cut i kind)

variable {e : Nat} (sub : CubeSub d e)

private abbrev pulledSeed := (augmentedRequest raw assoc bound cut i kind).restrict rootSeed sub

variable (restricted : CubeLifting.OnCube (relativeLower (augment raw assoc bound cut i kind))
  ((augmentedRequest raw assoc bound cut i kind).restrict rootSeed sub) (wall.pull sub))

local notation "NextSeed" => pulledSeed raw assoc bound cut i kind rootSeed sub
local notation "OldRequest" => request raw assoc bound cut (@thin) i kind extent ok rootSeed wall fits
local notation "NewRequest" => request raw assoc bound cut (@thin) i kind (extent.pull sub) (Cofibrations.original.pull ok sub)
  NextSeed (wall.pull sub) restricted

private theorem profile_pull :
    ((BrownRelativeLimitKan.requests Project).carrier ((Z).sort i)).restrict
      (rootProfileSeed raw assoc bound cut i kind rootSeed) sub = rootProfileSeed raw assoc bound cut i kind NextSeed :=
  Subtype.ext (Prod.ext rfl ((Forget).natural rootSeed.val.2 sub.lift))

private theorem request_pull : SignatureScopedInverseLift.Comparison (p := OldRequest) NewRequest sub where
  included := fun _ seen => seen
  extent := rfl
  base _ seen := (((BrownRelativeLimitKan.requests Project).arrow (arrow Z seen)).natural
    (rootProfileSeed raw assoc bound cut i kind rootSeed) sub).trans
      (congrArg ((BrownRelativeLimitKan.requests Project).arrow (arrow Z seen)).apply (profile_pull raw assoc bound cut i kind rootSeed sub))
  wall _ _ := Partial.values_heq rfl (fun _ _ _ => rfl)

private theorem fill_natural :
  (raw.entry i (bound i)).total.restrict (fillAugmented raw assoc bound cut (@thin) i interior kind extent ok rootSeed wall fits operations extra enough).value sub.lift =
    (fillAugmented raw assoc bound cut (@thin) i interior kind (extent.pull sub) (Cofibrations.original.pull ok sub)
      NextSeed (wall.pull sub) restricted operations extra enough).value :=
  SignatureScopedInverseLift.solve_compare Initial Local NewRequest sub
    (request_pull raw assoc bound cut (@thin) i kind extent ok rootSeed wall fits sub restricted)
    (initial raw assoc bound cut (@thin) i interior kind (extent.pull sub) (Cofibrations.original.pull ok sub) NextSeed (wall.pull sub) restricted)
    (fun j seen hit => (boundaryRead raw assoc bound cut i interior kind j seen hit).natural rootSeed.val.2 sub.lift)
    extra i (SignatureRootedScopedRequest.enters Z i) enough

end Substitution

section Descends

variable {j : shape.Node} (edge : shape.Edge i j) (atJ : cut ≤ shape.rank j) (childKind : Case raw assoc bound cut j)

private abbrev rawStep := raw.move edge (bound i) (bound j)
private abbrev profileStep := change raw assoc bound cut kind childKind edge
private abbrev childAug := augment raw assoc bound cut j childKind

local notation "RawStep" => rawStep raw bound i edge
local notation "ProfileStep" => profileStep raw assoc bound cut i kind edge childKind
local notation "ChildAug" => childAug raw assoc bound cut childKind

def nextSeed : ((endpoint (space raw assoc bound cut j childKind) false).pullback ChildAug).At d :=
  ⟨((RawStep).apply rootSeed.val.1, (ProfileStep).apply rootSeed.val.2),
    (((ProfileStep).natural rootSeed.val.2 (CubeSub.close false)).trans
      (congrArg (ProfileStep).apply rootSeed.property)).trans
      (congrArg (fun map => map.apply rootSeed.val.1) (augment_change raw assoc bound cut kind childKind edge))⟩

abbrev nextWall := CubeLifting.mapPartial (applyPaths (RawStep)) wall

include fits in
theorem nextFits : CubeLifting.OnCube (relativeLower ChildAug)
    (nextSeed raw assoc bound cut i kind rootSeed edge childKind) (nextWall raw bound i extent wall edge) := by
  intro e sub active
  apply Subtype.ext
  refine Prod.ext ?_ ?_
  · exact ((RawStep).natural (wall.value sub active) (CubeSub.close false)).trans
      ((congrArg (RawStep).apply (congrArg (fun p => p.val.1) (fits sub active))).trans
        (((RawStep).natural rootSeed.val.1 sub).symm))
  · exact (congrArg (fun map => map.apply (wall.value sub active)) (augment_change raw assoc bound cut kind childKind edge)).symm.trans
      ((congrArg (ProfileStep).apply (congrArg (fun p => p.val.2) (fits sub active))).trans
        (((ProfileStep).natural rootSeed.val.2 sub.lift).symm))

local notation "ChildSeed" => nextSeed raw assoc bound cut i kind rootSeed edge childKind
local notation "ChildWall" => nextWall raw bound i extent wall edge
local notation "ChildFits" => nextFits raw assoc bound cut i kind extent rootSeed wall fits edge childKind
local notation "Current" => request raw assoc bound cut (@thin) i kind extent ok rootSeed wall fits
local notation "ChildRequest" => request raw assoc bound cut (@thin) j childKind extent ok ChildSeed ChildWall ChildFits

private theorem profile_along : ((BrownRelativeLimitKan.requests Project).arrow ((Z).arrow edge)).apply
    (rootProfileSeed raw assoc bound cut i kind rootSeed) = rootProfileSeed raw assoc bound cut j childKind ChildSeed :=
  Subtype.ext (Prod.ext rfl (congrArg (fun map => map.apply rootSeed.val.2) (change_forget raw assoc bound cut kind childKind edge)).symm)

private theorem compare_child : SignatureScopedInverseLift.Comparison (p := Current) ChildRequest CubeSub.identity := by
  let basis := SignatureRootedScopedRequest.changeRoot Z (@thin) Project i extent ok (rootProfileSeed raw assoc bound cut i kind rootSeed)
    wall (rootProfileFits raw assoc bound cut i kind extent rootSeed wall fits) edge
  refine ⟨basis.included, basis.extent, ?_, fun a seen => basis.wall a seen⟩
  intro a seen
  exact (basis.base a seen).trans (congrArg (((BrownRelativeLimitKan.requests Project).arrow (arrow Z seen)).apply)
    (profile_along raw assoc bound cut i kind rootSeed edge childKind))

private theorem initial_child (a : shape.Node) (seen : (below (builtShape raw bound) j).holds a) (hit : shape.rank a < cut) :
    ((Initial).point a
      ((compare_child raw assoc bound cut (@thin) i kind extent ok rootSeed wall fits edge childKind).included a seen) hit).value =
      ((initial raw assoc bound cut (@thin) j atJ childKind extent ok ChildSeed ChildWall ChildFits).point a seen hit).value := by
  let first := fixedEdge raw bound cut i interior a (SignatureRootedScopedRequest.restrict Z edge a seen) hit
  let next := fixedEdge raw bound cut j atJ a seen hit
  have factor : first = shape.compose edge next := @Subsingleton.elim _ (@thin i a) _ _
  exact (congrArg (fun out => (read raw assoc bound cut kind out hit).apply rootSeed.val.2) factor).trans
    ((congrArg (fun map => map.apply rootSeed.val.2) (change_read raw assoc bound cut kind childKind edge next hit)).symm)

/-- Transporting an augmented request along an interior edge commutes
    with the actual scoped lift. The comparison uses the same retained
    boundary paths and original local matching operations. -/
theorem fill_descends : (RawStep).apply (fillAugmented raw assoc bound cut (@thin) i interior kind extent ok rootSeed wall fits
    operations extra enough).value = (fillAugmented raw assoc bound cut (@thin) j atJ childKind extent ok ChildSeed ChildWall ChildFits
      operations extra (Nat.lt_trans (shape.descends edge) enough)).value := by
  let there := SignatureRootedScopedRequest.enters Z j
  let cmp := compare_child raw assoc bound cut (@thin) i kind extent ok rootSeed wall fits edge childKind
  let earlier := Nat.lt_trans (shape.descends edge) enough
  let solved := SignatureScopedInverseLift.solve Initial Local extra
  let chosen := (solved.point j (cmp.included j there) earlier).value
  have child := SignatureScopedInverseLift.solve_compare Initial Local ChildRequest CubeSub.identity cmp
    (initial raw assoc bound cut (@thin) j atJ childKind extent ok ChildSeed ChildWall ChildFits)
    (fun a seen hit => (((pathDiagram (builtTotals raw)).carrier ((Z).sort a)).identity _).trans
      (initial_child raw assoc bound cut (@thin) i interior kind extent ok rootSeed wall fits edge atJ childKind a seen hit)) extra j there earlier
  exact (solved.natural edge (SignatureRootedScopedRequest.enters Z i) (cmp.included j there) enough earlier).trans
    ((((pathDiagram (builtTotals raw)).carrier ((Z).sort j)).identity chosen).symm.trans child)

end Descends

omit extent ok rootSeed wall fits in
/-- A uniform lower-path operation on the augmented map, built from
    the original relative matching maps and the held boundary. -/
def uniform : BrownDenominators.UniformFillers (over := relativeLower (augment raw assoc bound cut i kind)) Cofibrations.original where
  lifts extent ok seed wall fits := fillAugmented raw assoc bound cut (@thin) i interior kind extent ok seed wall fits operations extra enough
  natural ok seed wall fits sub restricted :=
    fill_natural raw assoc bound cut (@thin) i interior kind _ ok seed wall fits operations extra enough sub restricted

variable {A : Presheaf.{u+1}} (parameter : Map (space raw assoc bound cut i kind) A)
  (parameterKan : Kan Cofibrations.original parameter)

omit extent ok rootSeed wall fits in
/-- Compose the uniform scoped lifting operation with the chosen
    operation of the actual augmented parameter. -/
def chosen : Kan Cofibrations.original ((augment raw assoc bound cut i kind).thenMap parameter) :=
  DependentSum.composedKan parameterKan (BrownRelativeLimitKan.kanOfLowerUniform
    (uniform raw assoc bound cut (@thin) i interior kind operations extra enough))

omit extent ok rootSeed wall fits in
theorem preserves_parameter : (⟨augment raw assoc bound cut i kind, fun _ => rfl⟩ : FamilyMap
    ((augment raw assoc bound cut i kind).thenMap parameter) parameter (Map.identityMap _)).Preserves
      (chosen raw assoc bound cut (@thin) i interior kind operations extra enough parameter parameterKan) parameterKan :=
  DependentSum.projectsFirst_preserves parameterKan (BrownRelativeLimitKan.kanOfLowerUniform
    (uniform raw assoc bound cut (@thin) i interior kind operations extra enough))

end
end NatCubical.Glue.Sections.SignatureNativeReedyScopedLower
