import CubicalSignatureNativeSquareBoundaryProbes
import CubicalSignatureNativeTorusSquareCubeChart
import CubicalSignatureNativeGuardedCellCornerKan

namespace NatCubical.Glue.Sections.SignatureNativeTorusCells.SquareBoundaryChart

open BoundSides (CubeSub)
open SquareAxes
open SignatureIdentityCompiler (Context)
open SignatureNativeTorusSquareCubeChart (ClockSquare fuseMap onK_join onJ_join onK_projection onJ_projection name read read_name name_projects)
open SignatureNativeUniverseCotensors (join exterior clocks join_after join_split exterior_join clocks_join)
open SignatureNativeGuardedCellFilling (faceContext inclusion)
open SignatureNativeGuardedCellCorners (Goal corner precompose)
open SignatureNativePointedChoiceFilling (Cube maps restrict)
open SignatureAlgebraMapCubes (Parameters forget)

universe u

noncomputable section

private def tick : Map ClockSquare.{u+1} (representable 2) := ⟨ULift.down, fun _ _ => rfl⟩

private theorem allowed : Cofibrations.original.allows (squareBoundary 0) :=
  Cofibrations.original.union
    (Cofibrations.original.union (Extent.newest_allowed 1 false) (Extent.newest_allowed 1 true))
    (Cofibrations.original.union
      (Cofibrations.original.pull (Extent.newest_allowed 0 false) (dropK 0))
      (Cofibrations.original.pull (Extent.newest_allowed 0 true) (dropK 0)))

def face : CofibrantParameterFace Cofibrations.original ClockSquare.{u+1} :=
  CofibrantParameterFace.ofExtent (squareBoundary 0) allowed tick

private theorem face_at {e : Nat} (site : CubeSub 2 e) :
    (face.{u}).Holds ⟨Quot.mk _ site⟩ ↔ (squareBoundary 0).holds site :=
  CofibrantParameterFace.ofExtent_holds_name _ allowed tick _ site rfl

private theorem boundary_join {d e : Nat} (site : CubeSub 2 e) (outside : CubeSub d e) :
    (squareBoundary d).holds (join (n := d) site outside) ↔ (squareBoundary 0).holds site :=
  or_congr (or_congr (onK_join false site outside) (onK_join true site outside))
    (or_congr (onJ_join false site outside) (onJ_join true site outside))

private theorem named_face {d e : Nat} (input : (Parameters (faceContext face.{u}) d).At e) :
    (squareBoundary d).asFace.holds ((fuseMap 2 d).apply (input.1.val, input.2)) := by
  rcases input with ⟨⟨⟨site⟩, active⟩, outside⟩
  induction site using Quot.inductionOn with
  | _ site =>
    induction outside using Quot.inductionOn with
    | _ outside => exact (boundary_join site outside).mpr ((face_at.{u} site).mp active)

private def guardName (d : Nat) : Map (Parameters (faceContext face.{u}) d) (squareBoundary d).asFace.context where
  apply input := ⟨(fuseMap 2 d).apply (input.1.val, input.2), named_face input⟩
  natural input sub := Subtype.ext ((fuseMap 2 d).natural (input.1.val, input.2) sub)

variable {family context : Context.{u}} {over : Map family context} {d : Nat} {parameter : context.At d}

private def constantBase (parameter : context.At d) : Cube ClockSquare.{u+1} context d where
  apply point := (NatCubical.Glue.Sections.nameMap parameter).apply point.2
  natural point sub := (NatCubical.Glue.Sections.nameMap parameter).natural point.2 sub

def guardCube (boundary : Boundary over parameter) : Cube (faceContext face.{u}) family d :=
  (guardName d).thenMap (boundary.probes.asMap (fun _ => Classical.propDecidable _))

theorem guardCube_at (boundary : Boundary over parameter) {e : Nat} (site : CubeSub 2 e) (outside : CubeSub d e)
    (active : (face.{u}).Holds ⟨Quot.mk _ site⟩) :
    (guardCube boundary).apply (⟨⟨Quot.mk _ site⟩, active⟩, Quot.mk _ outside) =
      boundary.probes.value (join (n := d) site outside) ((boundary_join site outside).mpr ((face_at.{u} site).mp active)) :=
  boundary.probes.asMap_mk (fun _ => Classical.propDecidable _) _ _

theorem guardCube_k (boundary : Boundary over parameter) {e : Nat} (sign : Bool)
    (edge : CubeSub 1 e) (outside : CubeSub d e)
    (active : (face.{u}).Holds ⟨Quot.mk _ ((CubeSub.close sign : CubeSub 2 1).thenDo edge)⟩) :
    (guardCube boundary).apply (⟨⟨Quot.mk _ ((CubeSub.close sign : CubeSub 2 1).thenDo edge)⟩, active⟩, Quot.mk _ outside) =
      family.restrict (boundary.k sign) (join (n := d) edge outside) := by
  have names : join (n := d) ((CubeSub.close sign : CubeSub 2 1).thenDo edge) outside =
      (CubeSub.close sign : CubeSub ((d+1)+1) (d+1)).thenDo (join (n := d) edge outside) := by
    funext i
    exact Fin.cases (by cases sign <;> rfl) (fun _ => rfl) i
  have visible : (onK d sign).holds (join (n := d) ((CubeSub.close sign : CubeSub 2 1).thenDo edge) outside) :=
    names.symm ▸ (onK d sign).stable (Extent.newest_close_active (d+1) sign) (join (n := d) edge outside)
  refine (guardCube_at boundary _ outside active).trans ((boundary.partial_k _ _ sign visible).trans ?_)
  rw [names, ← cube_compose, show (dropK d).thenDo (CubeSub.close sign) = CubeSub.identity from weaken_close (d+1) sign,
    cube_left_identity]

theorem guardCube_j (boundary : Boundary over parameter) {e : Nat} (sign : Bool)
    (edge : CubeSub 1 e) (outside : CubeSub d e)
    (active : (face.{u}).Holds ⟨Quot.mk _ ((closeJ 0 sign).thenDo edge)⟩) :
    (guardCube boundary).apply (⟨⟨Quot.mk _ ((closeJ 0 sign).thenDo edge)⟩, active⟩, Quot.mk _ outside) =
      family.restrict (boundary.j sign) (join (n := d) edge outside) := by
  have names : join (n := d) ((closeJ 0 sign).thenDo edge) outside =
      (closeJ d sign).thenDo (join (n := d) edge outside) := by
    funext i
    exact Fin.cases rfl (Fin.cases (by cases sign <;> rfl) (fun _ => rfl)) i
  have visible : (onJ d sign).holds (join (n := d) ((closeJ 0 sign).thenDo edge) outside) :=
    names.symm ▸ (onJ d sign).stable (onJ_close d sign) (join (n := d) edge outside)
  refine (guardCube_at boundary _ outside active).trans ((boundary.partial_j _ _ sign visible).trans ?_)
  rw [names, ← cube_compose, dropJ_close, cube_left_identity]

private theorem guardCube_over (boundary : Boundary over parameter) :
    (guardCube boundary).thenMap over = (precompose (inclusion face) context).apply (constantBase parameter) := by
  apply Map.equal_of_apply_eq
  rintro e ⟨⟨⟨site⟩, active⟩, outside⟩
  induction site using Quot.inductionOn with
  | _ site =>
    induction outside using Quot.inductionOn with
    | _ outside =>
      exact ((congrArg over.apply (guardCube_at boundary site outside active)).trans
        (boundary.partial_over _ _)).trans (congrArg (context.restrict parameter) (clocks_join site outside))

/-- Name the four compatible faces in the actual guarded mapping
    corner, retaining the original reindexed ambient value. -/
def goal (boundary : Boundary over parameter) : (Goal face over).At d :=
  ⟨(constantBase parameter, guardCube boundary), guardCube_over boundary⟩

private theorem move_join {e r : Nat} (move : CubeSub d e) (site : CubeSub 2 r) (outside : CubeSub e r) :
    move.lift.lift.thenDo (join (n := e) site outside) = join (n := d) site (move.thenDo outside) := by
  have keepSite := exterior_join site outside
  have keepOutside := clocks_join site outside
  have leftSite : (exterior d 2).thenDo move.lift.lift = exterior e 2 := by
    funext axis
    exact Fin.cases rfl (Fin.cases rfl (fun impossible => Fin.elim0 impossible)) axis
  have leftOutside : (clocks d 2).thenDo move.lift.lift = move.thenDo (clocks e 2) := dropBoth_lift move
  have names₁ : (exterior d 2).thenDo (move.lift.lift.thenDo (join (n := e) site outside)) = site := by
    rw [← cube_compose, leftSite, keepSite]
  have names₂ : (clocks d 2).thenDo (move.lift.lift.thenDo (join (n := e) site outside)) = move.thenDo outside := by
    rw [← cube_compose, leftOutside, cube_compose, keepOutside]
  exact (join_split (n := d) (d := 2) (move.lift.lift.thenDo (join (n := e) site outside))).symm.trans
    ((congrArg (fun tick => join (n := d) tick _) names₁).trans (congrArg (join (n := d) site) names₂))

private theorem guardCube_change (boundary : Boundary over parameter) {e : Nat} (move : CubeSub d e)
    (other : Boundary over (context.restrict parameter move))
    (k : ∀ sign, family.restrict (boundary.k sign) move.lift = other.k sign)
    (j : ∀ sign, family.restrict (boundary.j sign) move.lift = other.j sign) :
    restrict (guardCube boundary) move = guardCube other := by
  apply Map.equal_of_apply_eq
  rintro r ⟨⟨⟨site⟩, active⟩, outside⟩
  induction site using Quot.inductionOn with
  | _ site =>
    induction outside using Quot.inductionOn with
    | _ outside =>
      change (guardCube boundary).apply (⟨⟨Quot.mk _ site⟩, active⟩, Quot.mk _ (move.thenDo outside)) =
        (guardCube other).apply (⟨⟨Quot.mk _ site⟩, active⟩, Quot.mk _ outside)
      have retained : (squareBoundary d).holds (move.lift.lift.thenDo (join (n := e) site outside)) :=
        (move_join move site outside).symm ▸ (boundary_join site (move.thenDo outside)).mpr ((face_at.{u} site).mp active)
      exact (guardCube_at boundary site (move.thenDo outside) active).trans
        ((boundary.probes.congruent (fun i valuation => congrArg (fun map => (map i).erase.eval valuation)
        (move_join move site outside).symm) _ retained).trans
          ((boundary.probes_change move other k j _ _ retained).trans (guardCube_at other site outside active).symm))

theorem goal_change (boundary : Boundary over parameter) {e : Nat} (move : CubeSub d e)
    (other : Boundary over (context.restrict parameter move))
    (k : ∀ sign, family.restrict (boundary.k sign) move.lift = other.k sign)
    (j : ∀ sign, family.restrict (boundary.j sign) move.lift = other.j sign) :
    (Goal face over).restrict (goal boundary) move = goal other := by
  apply Subtype.ext
  refine Prod.ext ?_ (guardCube_change boundary move other k j)
  apply Map.equal_of_apply_eq
  rintro r ⟨site, outside⟩
  induction outside using Quot.inductionOn with
  | _ outside => exact (context.compose parameter move outside).symm

theorem goal_change_with (boundary : Boundary over parameter) {e : Nat} (move : CubeSub d e)
    {next : context.At e} (sameBase : context.restrict parameter move = next) (other : Boundary over next)
    (k : ∀ sign, family.restrict (boundary.k sign) move.lift = other.k sign)
    (j : ∀ sign, family.restrict (boundary.j sign) move.lift = other.j sign) :
    (Goal face over).restrict (goal boundary) move = goal other := by
  subst next
  exact goal_change boundary move other k j

private theorem constant_name : name context (context.restrict parameter (dropBoth d)) = constantBase parameter :=
  name_projects context (Map.identityMap context) _ parameter rfl

private theorem over_name (value : family.At ((d+1)+1)) : (name family value).thenMap over = name context (over.apply value) := by
  apply Map.equal_of_apply_eq
  rintro e ⟨⟨site⟩, exterior⟩
  induction site using Quot.inductionOn with
  | _ site =>
    induction exterior using Quot.inductionOn with
    | _ outside => exact (over.natural value (join (n := d) site outside)).symm

private theorem corner_probes (boundary : Boundary over parameter) (value : family.At ((d+1)+1))
    (whole : (corner face over).apply (name family value) = goal boundary)
    {e : Nat} (site : CubeSub ((d+1)+1) e) (active : (squareBoundary 0).holds ((exterior d 2).thenDo site)) :
    ∃ visible : (squareBoundary d).holds site, family.restrict value site = boundary.probes.value site visible := by
  let clock := (exterior d 2).thenDo site
  let outside := (clocks d 2).thenDo site
  have seen := (face_at.{u} clock).mpr active
  have component := congrArg (fun goal : (Goal face over).At d => goal.val.2.apply
    (⟨⟨Quot.mk _ clock⟩, seen⟩, Quot.mk _ outside)) whole
  change family.restrict value (join (n := d) clock outside) =
    (guardCube boundary).apply (⟨⟨Quot.mk _ clock⟩, seen⟩, Quot.mk _ outside) at component
  have fused : join (n := d) clock outside = site := join_split (n := d) (d := 2) site
  have visible : (squareBoundary d).holds site := fused ▸ (boundary_join clock outside).mpr active
  refine ⟨visible, ?_⟩
  have named : family.restrict value (join (n := d) clock outside) = boundary.probes.value (join (n := d) clock outside) _ :=
    component.trans (guardCube_at boundary clock outside seen)
  simpa only [fused] using named

/-- At each rank an actual fibre of the guarded mapping corner reads
    exactly one full square with its original base and four faces. -/
theorem corner_name_iff (boundary : Boundary over parameter) (value : family.At ((d+1)+1)) :
    (corner face over).apply (name family value) = goal boundary ↔
      over.apply value = context.restrict parameter (dropBoth d) ∧
      (∀ k, family.restrict value (CubeSub.close k) = boundary.k k) ∧
      (∀ j, family.restrict value (closeJ d j) = boundary.j j) := by
  constructor
  · intro whole
    have projected : (name family value).thenMap over = constantBase parameter :=
      congrArg (fun chosen : (Goal face over).At d => chosen.val.1) whole
    have base := (over_name value).symm.trans (projected.trans constant_name.symm)
    refine ⟨(read_name context _).symm.trans ((congrArg (read context) base).trans (read_name context _)), ?_, ?_⟩
    · intro k
      have seen := Extent.newest_close_active (d+1) k
      obtain ⟨visible, reads⟩ := corner_probes boundary value whole (CubeSub.close k)
        (Or.inl (by cases k; exact Or.inl ((onK_projection _ _).mp seen); exact Or.inr ((onK_projection _ _).mp seen)))
      exact (reads.trans (boundary.partial_k _ visible k seen)).trans (by
        rw [show (dropK d).thenDo (CubeSub.close k) = CubeSub.identity from weaken_close (d+1) k, family.identity])
    · intro j
      have seen := onJ_close d j
      obtain ⟨visible, reads⟩ := corner_probes boundary value whole (closeJ d j)
        (Or.inr (by cases j; exact Or.inl ((onJ_projection _ _).mp seen); exact Or.inr ((onJ_projection _ _).mp seen)))
      exact (reads.trans (boundary.partial_j _ visible j seen)).trans (by rw [dropJ_close, family.identity])
  · rintro ⟨base, k, j⟩
    apply Subtype.ext
    refine Prod.ext ((over_name value).trans ((congrArg (name context) base).trans constant_name)) ?_
    apply Map.equal_of_apply_eq
    rintro e ⟨⟨⟨site⟩, active⟩, outside⟩
    induction site using Quot.inductionOn with
    | _ site =>
      induction outside using Quot.inductionOn with
      | _ outside =>
        exact (boundary.probes_restrict value k j (join (n := d) site outside)
          ((boundary_join site outside).mpr ((face_at.{u} site).mp active))).trans
            (guardCube_at boundary site outside active).symm

end
end NatCubical.Glue.Sections.SignatureNativeTorusCells.SquareBoundaryChart
