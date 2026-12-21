import CubicalSignatureKaposiKovacsDisplayedRules
import CubicalPresheafSigmaKan

namespace NatCubical.Glue.Sections.SignatureKaposiKovacsDisplayedRulesJ

open SignatureKaposiKovacsDisplayedRules (Endpoints overLine memberProof)
open BasedIdentity
open BoundSides (CubeSub)

universe u v w z q

variable {Γ : Presheaf.{v}} (underlying : PointedFamily.{w,v} Γ)
  (predicate : Fibrant.{w,q} underlying.total)
  (lift : Map Γ predicate.family.total)
  (liftAt : ∀ {d : Nat} (parameter : Γ.At d),
    predicate.family.projection.apply (lift.apply parameter) = underlying.point.apply parameter)

/-- The displayed source point fixes the lower end of the actual
total based path, including its original algebraic component. -/
def liftedPointed : PointedFamily.{max w q,v} Γ where
  total := predicate.family.total
  over := predicate.family.projection.thenMap underlying.over
  point := lift
  atPoint parameter := (congrArg underlying.over.apply (liftAt parameter)).trans (underlying.atPoint parameter)

def pointedProjection :
    PointedMap (liftedPointed underlying predicate lift liftAt) underlying (Map.identityMap Γ) :=
  ⟨⟨predicate.family.projection, fun _ => rfl⟩, liftAt⟩

set_option hygiene false in
local notation "Lifted" => liftedPointed underlying predicate lift liftAt

set_option hygiene false in
local notation "Projection" => pointedProjection underlying predicate lift liftAt

variable (original : Motive.{w,v,z} underlying)

/-- Read both the actual lifted binders and the actual base result of
the motive, with their agreement witnessed by the dependent pullback. -/
abbrev JointMotive := original.over.pullback (Projection).basedMap

def jointMethod : Map Γ (JointMotive underlying predicate lift liftAt original) where
  apply parameter := ⟨((Lifted).reflValue parameter, original.method.apply parameter),
    (original.atMethod parameter).trans ((Projection).refl parameter).symm⟩
  natural parameter sub := Subtype.ext (Prod.ext
    ((Lifted).reflexivity.natural parameter sub) (original.method.natural parameter sub))

/-- The inputs to the displayed rule are the dependent motive and
its method over reflexivity. No lifting of a J result or computation
path is an input to this structure. -/
structure MotiveDisplay where
  family : Fibrant.{max v w z q,u} (JointMotive underlying predicate lift liftAt original)
  method : Map Γ family.family.total
  methodAt : ∀ {d : Nat} (parameter : Γ.At d),
    family.family.projection.apply (method.apply parameter) =
      (jointMethod underlying predicate lift liftAt original).apply parameter

variable (display : MotiveDisplay underlying predicate lift liftAt original)

namespace MotiveDisplay

/-- Pull back the base motive with its original chosen Kan operations,
then calculate the total composition by its dependent sum with the
display. The second composition uses the entire chosen first filler. -/
def totalMotive : Motive (Lifted) where
  total := display.family.family.total
  over := display.family.family.projection.thenMap (original.over.pullbackProjection (Projection).basedMap)
  kan := DependentSum.composedKan
    ((original.over.pullbackLift (Projection).basedMap).liftKan original.kan) display.family.kan
  method := display.method
  atMethod parameter := congrArg (original.over.pullbackProjection (Projection).basedMap).apply (display.methodAt parameter)

/-- This projection preserves composition by construction, rather
than imposing a new strict computation condition on a displayed J. -/
def motiveProjection : MotiveMap (Projection) (totalMotive underlying predicate lift liftAt original display) original := by
  let first := DependentSum.projectsFirst
    (original.over.pullbackProjection (Projection).basedMap) display.family.family.projection
  let second := original.over.pullbackFamilyMap (Projection).basedMap
  refine ⟨first.thenFamily second, ?_, ?_⟩
  · exact FamilyMap.Preserves.thenFamily (first := first) (next := second)
      (DependentSum.projectsFirst_preserves
        ((original.over.pullbackLift (Projection).basedMap).liftKan original.kan) display.family.kan)
      ((original.over.pullbackLift (Projection).basedMap).liftKan_preserves original.kan)
  · intro d parameter
    exact congrArg (fun value : (JointMotive underlying predicate lift liftAt original).At d => value.val.2)
      (display.methodAt parameter)

/-- The constructed displayed eliminator projects to the actual base
eliminator, including its chosen relative composition. -/
theorem eliminate_projects {d : Nat} (input : (Lifted).Based d) :
    (motiveProjection underlying predicate lift liftAt original display).values.value.apply
      ((totalMotive underlying predicate lift liftAt original display).eliminate input) =
        original.eliminate ((Projection).basedMap.apply input) :=
  (motiveProjection underlying predicate lift liftAt original display).eliminate input

/-- Its propositional computation is a full lifted cube over the
actual original computation, with two signed faces. -/
theorem beta_projects {d : Nat} (parameter : Γ.At d) :
    (motiveProjection underlying predicate lift liftAt original display).values.value.apply
      ((totalMotive underlying predicate lift liftAt original display).beta parameter)
        = original.beta parameter :=
  (motiveProjection underlying predicate lift liftAt original display).beta parameter

theorem beta_faces {d : Nat} (parameter : Γ.At d) :
    let motive := totalMotive underlying predicate lift liftAt original display
    motive.total.restrict (motive.beta parameter) (CubeSub.close false) =
      motive.eliminate ((Lifted).reflValue parameter) ∧
    motive.total.restrict (motive.beta parameter) (CubeSub.close true) = display.method.apply parameter :=
  ⟨(totalMotive underlying predicate lift liftAt original display).beta_lower parameter,
    (totalMotive underlying predicate lift liftAt original display).beta_upper parameter⟩

/-- After actual contextual pullback, read the displayed elimination
by projecting the same calculated value, with both arguments retained. -/
theorem eliminate_substitution {Δ : Presheaf.{u}} (change : Map Δ Γ)
    {d : Nat} (input : ((Lifted).reindex change).Based d) :
    let motive := totalMotive underlying predicate lift liftAt original display
    let map := motiveProjection underlying predicate lift liftAt original display
    map.values.value.apply ((motive.reindexMap change).values.value.apply ((motive.reindex change).eliminate input)) =
      original.eliminate ((Projection).basedMap.apply (((Lifted).reindexMap change).basedMap.apply input)) :=
  (congrArg (motiveProjection underlying predicate lift liftAt original display).values.value.apply
    ((totalMotive underlying predicate lift liftAt original display).eliminate_reindex change input)).trans
      (eliminate_projects underlying predicate lift liftAt original display _)

/-- The whole displayed β line, not just its endpoints, commutes with
contextual substitution followed by the base projection. -/
theorem beta_substitution {Δ : Presheaf.{u}} (change : Map Δ Γ)
    {d : Nat} (parameter : Δ.At d) :
    let motive := totalMotive underlying predicate lift liftAt original display
    let map := motiveProjection underlying predicate lift liftAt original display
    map.values.value.apply ((motive.reindexMap change).values.value.apply ((motive.reindex change).beta parameter)) =
      original.beta (change.apply parameter) :=
  (congrArg (motiveProjection underlying predicate lift liftAt original display).values.value.apply
    ((totalMotive underlying predicate lift liftAt original display).beta_reindex change parameter)).trans
      (beta_projects underlying predicate lift liftAt original display _)

end MotiveDisplay

section ActualProof

variable (algebraic : PathLine Γ underlying.over) (ends : Endpoints algebraic predicate)
  {d : Nat} (proof : algebraic.displayed.total.At d)
  (witness : (overLine algebraic predicate ends).Member proof)
  (along : underlying.over.apply proof.2.value = Γ.restrict proof.1 CubeSub.weaken)
  (source : (ends.lift false).apply proof.1 = lift.apply proof.1)

/-- A displayed member or code identity supplies the actual
total based argument, preserving the full base proof and endpoint. -/
def actualInput : (Lifted).Based d where
  parameter := proof.1
  path := witness.value
  along := (congrArg underlying.over.apply witness.atLine).trans along
  starts := (witness.endpoint false).trans source

theorem actualInput_projects (origin : underlying.Based d)
    (sameParameter : proof.1 = origin.parameter) (samePath : proof.2.value = origin.path) :
    (Projection).basedMap.apply (actualInput underlying predicate lift liftAt algebraic ends proof witness along source) =
      origin :=
  PointedFamily.Based.equal sameParameter (witness.atLine.trans samePath)

end ActualProof


section NativeMember

open SignatureIdentityCompiler SignatureSurface

variable {Ξ : Context.{u}} (identity : MemberIdentity Ξ)
  (predicate : Fibrant.{u+1,q} identity.ambient.family.total)
  (ends : Endpoints identity.line predicate)

private theorem memberLower {d : Nat} (parameter : Ξ.At d) :
    predicate.family.projection.apply ((ends.lift false).apply parameter) =
      identity.binder.pointed.point.apply parameter :=
  ends.projects false parameter

/-- A checked universe-member identity supplies the based J input
through its actual Russell decoding and displayed witness. -/
def memberInput (written : MemberAt identity.code) {d : Nat} (parameter : Ξ.At d)
    (witness : (overLine identity.line predicate ends).Member ((memberProof identity written).apply parameter)) :
    (liftedPointed identity.binder.pointed predicate (ends.lift false) (memberLower identity predicate ends)).Based d :=
  let proof := (memberProof identity written).apply parameter
  actualInput identity.binder.pointed predicate (ends.lift false) (memberLower identity predicate ends)
    identity.line ends proof witness proof.2.atLine rfl

theorem memberInput_projects (written : MemberAt identity.code) {d : Nat} (parameter : Ξ.At d)
    (witness : (overLine identity.line predicate ends).Member ((memberProof identity written).apply parameter)) :
    let decoded := cast (congrArg SectionAt identity.code_decodes) written
    (pointedProjection identity.binder.pointed predicate (ends.lift false) (memberLower identity predicate ends)).basedMap.apply
      (memberInput identity predicate ends written parameter witness) =
      (identity.arguments decoded.term.name decoded.atParameter).identity.apply parameter := by
  apply PointedFamily.Based.equal
  · rfl
  · exact witness.atLine

end NativeMember

section NativeCode

open SignatureIdentityCompiler SignatureSurface

variable {Ξ : Context.{u}} (identity : CodeIdentity Ξ)
  (predicate : Fibrant.{u+1,q} identity.binder.pointed.total)
  (ends : Endpoints identity.line predicate)

private theorem codeLower {d : Nat} (parameter : Ξ.At d) :
    predicate.family.projection.apply ((ends.lift false).apply parameter) =
      identity.binder.pointed.point.apply parameter :=
  ends.projects false parameter

/-- The code-identity case supplies the exact underlying code line
to the displayed eliminator, rather than replacing it by endpoints. -/
def codeInput (written : LargePathAt identity) {d : Nat} (parameter : Ξ.At d)
    (witness : (overLine identity.line predicate ends).Member (written.term.name.apply parameter)) :
    (liftedPointed identity.binder.pointed predicate (ends.lift false) (codeLower identity predicate ends)).Based d :=
  let proof := written.term.name.apply parameter
  actualInput identity.binder.pointed predicate (ends.lift false) (codeLower identity predicate ends)
    identity.line ends proof witness proof.2.atLine rfl

theorem codeInput_projects (written : LargePathAt identity) {d : Nat} (parameter : Ξ.At d)
    (witness : (overLine identity.line predicate ends).Member (written.term.name.apply parameter)) :
    (pointedProjection identity.binder.pointed predicate (ends.lift false) (codeLower identity predicate ends)).basedMap.apply
      (codeInput identity predicate ends written parameter witness) =
        (identity.arguments written.term.name written.atParameter).identity.apply parameter := by
  exact PointedFamily.Based.equal rfl witness.atLine

end NativeCode

end NatCubical.Glue.Sections.SignatureKaposiKovacsDisplayedRulesJ
