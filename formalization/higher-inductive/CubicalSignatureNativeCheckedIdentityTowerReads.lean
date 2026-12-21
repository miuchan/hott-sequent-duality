import CubicalSignatureNativeCheckedIdentityTower

namespace NatCubical.Glue.Sections.SignatureNativeCheckedIdentityTower

open BoundSides (CubeSub)
open SignatureIdentityCompiler (Context)
open SignatureKaposiKovacsSyntax (Host RawTerm)
open SignatureNativeMixedPrefixes (Prefix)
open SignatureNativePrefixExpressions (Shape Morphism)
open SignatureNativePrefixCodeLineModels (Endpoint)
open SignatureNativePrefixMemberIdentitySemantics
  (SelectedMember evaluatedIdentity meaning_endpoint evaluated evaluatedProofLine members members_at)
open SignatureNativePrefixCodeLineEndpointSubstitution (reindex includeFamily change_reads)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels
open BrownMappingPaths (paths applyPaths endpoint)

universe u

noncomputable section
set_option maxHeartbeats 1200000

variable {B : Context.{u}} {P : Prefix B} {host : Host.{u}}

private def readTotal {S : Shape P.paths} {A E : Endpoint S} (same : A = E) (X : P.models.Obj) :
    Map (A.family X).family.total (E.family X).family.total := same ▸ Map.identityMap _

private theorem readTotal_change {S : Shape P.paths} {A E : Endpoint S} (same : A = E)
    {X Y : P.models.Obj} (f : P.models.Hom X Y) :
    (A.change f).value.thenMap (readTotal same Y) = (readTotal same X).thenMap (E.change f).value := by
  cases same
  rfl

private theorem readTotal_projection {S : Shape P.paths} {A E : Endpoint S} (same : A = E) (X : P.models.Obj) :
    (readTotal same X).thenMap (E.family X).family.projection = (A.family X).family.projection := by
  cases same
  rfl

namespace Stage

variable (stage : Stage P host) {first last : RawTerm}
  (left : SelectedMember stage.meaning stage.motion first)
  (right : SelectedMember stage.meaning stage.motion last)

/-- Read a whole successor proof in the literal ambient display from
    which its two endpoints were checked. -/
def readStep (X : P.models.Obj) :
    Map (((stage.memberIdentity left right).endpoint.family X).family.total) (paths (stage.endpoint.family X).family.total) :=
  (readTotal (meaning_endpoint stage.meaning stage.motion left right) X).thenMap
    (evaluatedProofLine stage.meaning stage.motion left right X)

theorem readStep_change {X Y : P.models.Obj} (f : P.models.Hom X Y) :
    ((stage.memberIdentity left right).endpoint.change f).value.thenMap (readStep stage left right Y) =
      (readStep stage left right X).thenMap (applyPaths (stage.endpoint.change f).value) :=
  (congrArg (fun m => m.thenMap (evaluatedProofLine stage.meaning stage.motion left right Y))
    (readTotal_change (meaning_endpoint stage.meaning stage.motion left right) f)).trans
    (congrArg (readTotal (meaning_endpoint stage.meaning stage.motion left right) X).thenMap
      (SignatureNativePrefixMemberIdentitySemantics.proofLine_change (evaluated stage.meaning stage.motion)
        (Morphism.id stage.site.input) (members stage.meaning stage.motion left right)
        (members_at stage.meaning stage.motion left right) f))

def readFace (X : P.models.Obj) (side : Bool) :=
  (readStep stage left right X).thenMap (BrownMappingPaths.endpoint (stage.endpoint.family X).family.total side)

theorem readFace_checked (X : P.models.Obj) (side : Bool) :
    readFace stage left right X side = ((stage.memberIdentity left right).endpoint.family X).family.projection.thenMap
      ((members stage.meaning stage.motion left right side).map X) :=
  (congrArg (readTotal (meaning_endpoint stage.meaning stage.motion left right) X).thenMap
    (SignatureNativePrefixMemberIdentitySemantics.proofLine_end (evaluated stage.meaning stage.motion)
      (Morphism.id stage.site.input) (members stage.meaning stage.motion left right)
      (members_at stage.meaning stage.motion left right) X side)).trans
    (congrArg (fun m => m.thenMap ((members stage.meaning stage.motion left right side).map X))
      (readTotal_projection (meaning_endpoint stage.meaning stage.motion left right) X))

theorem readFace_change {X Y : P.models.Obj} (f : P.models.Hom X Y) (side : Bool) :
    ((stage.memberIdentity left right).endpoint.change f).value.thenMap (readFace stage left right Y side) =
      (readFace stage left right X side).thenMap (stage.endpoint.change f).value :=
  (congrArg (fun m => m.thenMap (BrownMappingPaths.endpoint (stage.endpoint.family Y).family.total side))
    (readStep_change stage left right f)).trans (Map.equal_of_apply_eq fun point =>
      (stage.endpoint.change f).value.natural ((readStep stage left right X).apply point) (CubeSub.close side))

variable (step : stage.Substitution)

/-- Read back a member through an actual change of earlier arity. -/
def readSubstitution (X : P.models.Obj) :
    Map (((stage.changeSite step).endpoint.family X).family.total) ((stage.endpoint.family X).family.total) :=
  (readTotal step.reads X).thenMap (includeFamily stage.endpoint step.arity X).value

theorem readSubstitution_change {X Y : P.models.Obj} (f : P.models.Hom X Y) :
    ((stage.changeSite step).endpoint.change f).value.thenMap (readSubstitution stage step Y) =
      (readSubstitution stage step X).thenMap (stage.endpoint.change f).value :=
  (congrArg (fun m => m.thenMap (includeFamily stage.endpoint step.arity Y).value)
    (readTotal_change step.reads f)).trans
    (congrArg (readTotal step.reads X).thenMap (change_reads stage.endpoint step.arity f))

end Stage

namespace Tower

variable {root current : Stage P host} {n : Nat}

/-- Any ordered choice of signed faces gives the actual map from a
    final proof member to the original ambient member. Arity changes
    insert their original Cartesian inclusions. -/
def readAncestor (X : P.models.Obj) :
    {n : Nat} → {current : Stage P host} → Tower root n current → (Fin n → Bool) →
      Map ((current.endpoint.family X).family.total) ((root.endpoint.family X).family.total)
  | _, _, .root, _ => Map.identityMap _
  | _, _, .identity (n := n) (stage := stage) prior left right, sides =>
    (stage.readFace left right X (sides (Fin.last n))).thenMap
      (readAncestor X prior (fun i => sides i.castSucc))
  | _, _, .substitute (stage := stage) prior step, sides =>
    (stage.readSubstitution step X).thenMap (readAncestor X prior sides)

/-- The ancestral reads commute with the actual strict model maps for
    all signed choices and all intermediate arity changes. -/
theorem readAncestor_change {X Y : P.models.Obj} (f : P.models.Hom X Y) (tower : Tower root n current) :
    ∀ sides : Fin n → Bool,
      (current.endpoint.change f).value.thenMap (readAncestor Y tower sides) =
        (readAncestor X tower sides).thenMap (root.endpoint.change f).value := by
  induction tower with
  | root => intro _; rfl
  | @identity n stage prior _ _ left right ih =>
    intro sides
    exact (congrArg (fun m => m.thenMap (readAncestor Y prior (fun i => sides i.castSucc)))
      (stage.readFace_change left right f (sides (Fin.last n)))).trans
        (congrArg (stage.readFace left right X (sides (Fin.last n))).thenMap
          (ih (fun i => sides i.castSucc)))
  | @substitute n stage prior step ih =>
    intro sides
    exact (congrArg (fun m => m.thenMap (readAncestor Y prior sides)) (stage.readSubstitution_change step f)).trans
      (congrArg (stage.readSubstitution step X).thenMap (ih sides))

/-- Read a member actually lifted by the tower's Cartesian comparison.
    Every signed ancestry reaches the corresponding old member. -/
theorem readAncestor_transport {X Y : P.models.Obj} {d : Nat}
    (f : P.models.Hom X Y) (seed : (root.endpoint.change f).Lift)
    (tower : Tower root n current) (sides : Fin n → Bool)
    (parameter : (current.site.input.space X).At d)
    (member : (current.endpoint.family Y).family.total.At d)
    (fits : (current.endpoint.family Y).family.projection.apply member =
      (current.site.input.change f).apply parameter) :
    (root.endpoint.change f).value.apply
      ((readAncestor X tower sides).apply ((tower.transport f seed).lift parameter member fits)) =
      (readAncestor Y tower sides).apply member :=
  (congrArg (fun m => m.apply ((tower.transport f seed).lift parameter member fits))
    (readAncestor_change f tower sides)).symm.trans
    (congrArg (readAncestor Y tower sides).apply ((tower.transport f seed).lift_value parameter member fits))

section Graph

open SignatureNativeDependentProofGraphTargets (graphArrow generated)

variable {X Y : P.models.Obj} (f : P.models.Hom X Y) (tower : Tower root n current)
  (before : Fibrant.{u+1,u} (current.proofArity.space X))
  (after : Fibrant.{u+1,u} (current.proofArity.space Y))
  (payload : FamilyMap before.family.projection after.family.projection (current.proofArity.change f))

/-- The actual payload graph comparison also preserves every ancestral
    signed member read of its named proof parameter. -/
theorem graphAncestor_change (sides : Fin n → Bool) :
    ((graphArrow current.endpoint current.motion before after f payload).value.value.thenMap
      (generated current.endpoint current.motion after).projection).thenMap (readAncestor Y tower sides) =
    ((generated current.endpoint current.motion before).projection.thenMap (readAncestor X tower sides)).thenMap
      (root.endpoint.change f).value :=
  Map.equal_of_apply_eq fun point =>
    (congrArg (readAncestor Y tower sides).apply ((graphArrow current.endpoint current.motion before after f payload).value.over point)).trans
      (congrArg (fun m => m.apply ((generated current.endpoint current.motion before).projection.apply point))
        (readAncestor_change f tower sides))

end Graph

section Append

variable {middle : Stage P host} {m : Nat} (before : Tower root m middle)

/-- Continue a checked tower at the actual reached dependent stage. -/
def append : {n : Nat} → {current : Stage P host} → Tower middle n current → Tower root (m+n) current
  | _, _, .root => before
  | _, _, .identity prior left right => .identity (append prior) left right
  | _, _, .substitute prior step => .substitute (append prior) step

/-- Join the signed choices in their original checked order. -/
def joinSides {m n : Nat} (first : Fin m → Bool) (last : Fin n → Bool) : Fin (m+n) → Bool :=
  fun i => Fin.addCases (motive := fun _ => Bool) first last i

private theorem sides_beforeLast {m n : Nat} (first : Fin m → Bool) (last : Fin (n+1) → Bool) :
    (fun j : Fin (m+n) => joinSides first last j.castSucc) =
      joinSides first (fun j => last j.castSucc) := by
  funext j
  refine Fin.addCases ?_ ?_ j
  · intro j
    have next : (j.castAdd n).castSucc = j.castAdd (n+1) := Fin.ext rfl
    rw [next]; simp only [joinSides, Fin.addCases_left]
  · intro j
    have next : (j.natAdd m).castSucc = j.castSucc.natAdd m := Fin.ext rfl
    rw [next]; simp only [joinSides, Fin.addCases_right]

private theorem sides_last {m n : Nat} (first : Fin m → Bool) (last : Fin (n+1) → Bool) :
    joinSides first last (Fin.last (m+n)) = last (Fin.last n) := by
  have index : Fin.last (m+n) = (Fin.last n).natAdd m := Fin.ext rfl
  rw [index]; exact Fin.addCases_right (Fin.last n)

/-- Ancestral member reads compose strictly, using precisely the
    corresponding signed choices from the two checked tower segments. -/
theorem readAncestor_append (X : P.models.Obj) (after : Tower middle n current) (early : Fin m → Bool) :
    ∀ late : Fin n → Bool, readAncestor X (before.append after) (joinSides early late) =
      (readAncestor X after late).thenMap (readAncestor X before early) := by
  induction after with
  | root =>
    intro late
    have signs : joinSides early late = early := by
      funext i
      exact Fin.addCases_left (motive := fun _ => Bool) (n := 0) (left := early) (right := late) i
    change readAncestor X before (joinSides early late) = readAncestor X before early
    rw [signs]
  | @identity n stage prior _ _ left right ih =>
    intro late
    change (stage.readFace left right X (joinSides early late (Fin.last (m+n)))).thenMap
      (readAncestor X (before.append prior) (fun j => joinSides early late j.castSucc)) =
      ((stage.readFace left right X (late (Fin.last n))).thenMap
        (readAncestor X prior (fun j => late j.castSucc))).thenMap (readAncestor X before early)
    rw [sides_last, sides_beforeLast, ih]
    rfl
  | @substitute n stage prior step ih =>
    intro late
    exact congrArg (stage.readSubstitution step X).thenMap (ih late)

end Append

end Tower

end
end NatCubical.Glue.Sections.SignatureNativeCheckedIdentityTower
