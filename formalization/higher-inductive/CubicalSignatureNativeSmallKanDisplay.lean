import CubicalSignatureNativeRelativeKanSmallness

namespace NatCubical.Glue.Sections.SignatureNativeSmallKanDisplay

open BoundSides (CubeSub)
open SignatureIdentityCompiler (Context)
open SignatureNativeRelativeKanSmallness (Small realize realization)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels
open CubicalMaps (Iso)
open BrownDenominators (UniformFillers)

universe u

noncomputable section

variable {A E : Context.{u}} (over : Map E A) (small : Small.{u} E)

private abbrev lower := realize small
private abbrev chart := realization small
private abbrev parameter := (chart small).backward.thenMap over

private abbrev Fibre {d : Nat} (point : A.At d) :=
  {name : (lower small).At d // (parameter over small).apply name = point}

private def pull {d e : Nat} {point : A.At d} (member : Fibre over small point) (sub : CubeSub d e) :
    Fibre over small (A.restrict point sub) :=
  ⟨(lower small).restrict member.val sub, ((parameter over small).natural member.val sub).symm.trans
    (congrArg (fun i => A.restrict i sub) member.property)⟩

private theorem fibre_ext {d : Nat} {a b : A.At d} (base : a = b)
    {first : Fibre over small a} {next : Fibre over small b} (values : first.val = next.val) :
    HEq first next := by
  cases base
  exact heq_of_eq (Subtype.ext values)

/-- Present a degreewise small total presheaf as a displayed family over
    its exact original base. The base itself need not be small. -/
def displayed : Displayed.{u+1,u} A where
  fibre point := Fibre over small point
  restrict member sub := pull over small member sub
  identity member := fibre_ext over small (A.identity _) ((lower small).identity member.val)
  compose member first next := fibre_ext over small (A.compose _ first next) ((lower small).compose member.val first next)
  congruent := fun {_ _ _} member {_ _} same =>
    fibre_ext over small (A.congruent _ same) ((lower small).congruent member.val same)

def decode : FamilyMap (displayed over small).projection over (Map.identityMap A) where
  value := ⟨fun point => (chart small).backward.apply point.2.val,
    fun point sub => (chart small).backward.natural point.2.val sub⟩
  over point := point.2.property

def encode : FamilyMap over (displayed over small).projection (Map.identityMap A) where
  value := ⟨fun point => ⟨over.apply point, ⟨(chart small).forward.apply point,
    congrArg over.apply ((chart small).backward_forward point)⟩⟩,
    fun point sub => Sigma.ext (over.natural point sub)
      (fibre_ext over small (over.natural point sub) ((chart small).forward.natural point sub))⟩
  over _ := rfl

theorem encode_decode :
    (encode over small).value.thenMap (decode over small).value = Map.identityMap E :=
  Map.equal_of_apply_eq fun point => (chart small).backward_forward point

theorem decode_encode :
    (decode over small).value.thenMap (encode over small).value = Map.identityMap (displayed over small).total :=
  Map.equal_of_apply_eq fun point => Sigma.ext point.2.property
    (fibre_ext over small point.2.property ((chart small).forward_backward point.2.val))

/-- The two names are inverse on every generalized cube. -/
def iso : Iso (displayed over small).total E where
  forward := (decode over small).value
  backward := (encode over small).value
  backward_forward point := congrArg (fun map => map.apply point) (decode_encode over small)
  forward_backward point := congrArg (fun map => map.apply point) (encode_decode over small)

private def lift : (decode over small).Lift where
  lift param value fits :=
    ⟨param, ⟨(chart small).forward.apply value, (congrArg over.apply ((chart small).backward_forward value)).trans fits⟩⟩
  lift_parameter _ _ _ := rfl
  lift_value _ value _ := (chart small).backward_forward value
  ext := by
    intro d first next base same
    have found := congrArg (chart small).forward.apply same
    exact Sigma.ext base (fibre_ext over small base
      (((chart small).forward_backward first.2.val).symm.trans
        (found.trans ((chart small).forward_backward next.2.val))))

variable (chosen : Kan Cofibrations.original over)

/-- Keep the prescribed Kan operation under the inverse total-space
    chart. No fresh choice of composition is made in the reification. -/
def model : Fibrant.{u+1,u} A :=
  ⟨displayed over small, (lift over small).liftKan chosen⟩

theorem decode_preserves :
    (decode over small).Preserves (model over small chosen).kan chosen :=
  (lift over small).liftKan_preserves chosen

theorem encode_preserves : (encode over small).Preserves chosen (model over small chosen).kan := by
  intro d box ok
  let push := encode over small
  let pull := decode over small
  have exactBox : pull.mapBox (push.mapBox box) = box := by
    refine Box.ext_components (left := pull.mapBox (push.mapBox box)) (right := box) rfl rfl
      ((iso over small).forward_backward box.cap) ?_
    intro e sub visible _
    exact (iso over small).forward_backward (box.side.value sub visible)
  let there := (model over small chosen).kan.compose (push.mapBox box) ok
  have decoded : pull.value.apply there = chosen.compose box ok :=
    (decode_preserves over small chosen (push.mapBox box) ok).trans (chosen.compose_equal exactBox _ _)
  exact (congrArg push.value.apply decoded).symm.trans ((iso over small).backward_forward there)

theorem map_preserves {D V : Context.{u}} {nextOver : Map V D} {base : Map A D}
    (move : FamilyMap over nextOver base) (targetKan : Kan Cofibrations.original nextOver)
    (preserves : move.Preserves chosen targetKan) :
    ((decode over small).thenFamily move).Preserves (model over small chosen).kan targetKan :=
  FamilyMap.Preserves.thenFamily (decode_preserves over small chosen) preserves

/-- The reification also transports a genuine uniform marked lift on
    any named request from the original total space. -/
def namedUniform {V : Context.{u}} (move : Map E V)
    (uniform : UniformFillers (over := move) Cofibrations.original) :
    UniformFillers (over := (decode over small).value.thenMap move) Cofibrations.original :=
  UniformFillers.retract (larger := move) {
    intoDomain := (decode over small).value
    backDomain := (encode over small).value
    intoBase := Map.identityMap V
    backBase := Map.identityMap V
    intoSquare _ := rfl
    backSquare point := congrArg move.apply ((iso over small).forward_backward point)
    domainCancel := (iso over small).backward_forward
    baseCancel _ := rfl
  } uniform

end
end NatCubical.Glue.Sections.SignatureNativeSmallKanDisplay
