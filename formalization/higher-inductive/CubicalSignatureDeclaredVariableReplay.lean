import CubicalSignatureComputationScopeReindex
import CubicalFibrantReindexIso

namespace NatCubical.Glue.Sections.SignatureDeclaredVariableReplay

open SignatureIdentityCompiler (Context)
open SignatureSurface (Term)
open SignatureLargeFormations (Formed)
open SignatureLexicalTypeClosure (TypeAt TypeForm Value)
open SignatureLargeApplication (Over)
open SignatureCompleteSignature (Locals bind)
open SignatureComputationScopes (State)
open SignatureComputationScopeReindex (Aligned ScopeMap ValueRelation)

universe u a b c d e f

noncomputable section

variable {Γ Δ : Context.{u}}

/-- Compare two actual bound values over a Cartesian square of their
    historical formations. Their original lexical formation records
    can have different bases and different expression trees. -/
inductive BoundTransport (change : Map Δ Γ) : Value Γ → Value Δ → Prop where
  | along {X Y : Context.{u}} {old : TypeForm X} {next : TypeForm Y}
      {first : Map Γ X} {later : Map Δ Y} {base : Map Y X}
      {original : Term Γ old.formed.total} {shifted : Term Δ next.formed.total}
      {originalAt : Over old.formed.projection first original}
      {shiftedAt : Over next.formed.projection later shifted}
      (formed : FamilyMap next.formed.projection old.formed.projection base)
      (cartesian : Nonempty formed.Lift)
      (parameters : later.thenMap base = change.thenMap first)
      (named : shifted.name.thenMap formed.value = change.thenMap original.name) :
      BoundTransport change (.bound ⟨X, old, first⟩ original originalAt)
        (.bound ⟨Y, next, later⟩ shifted shiftedAt)

theorem BoundTransport.weaken {A B : Context.{u}} {change : Map Δ Γ}
    {first : Map A Γ} {later : Map B Δ} (square : FamilyMap later first change)
    {original : Value Γ} {shifted : Value Δ} (compared : BoundTransport change original shifted) :
    BoundTransport square.value (original.weaken first) (shifted.weaken later) := by
  cases compared with
  | @along X Y old next initial final base original shifted originalAt shiftedAt formed cartesian parameters named =>
    refine .along (originalAt := fun point => originalAt (first.apply point))
      (shiftedAt := fun point => shiftedAt (later.apply point)) formed cartesian ?_ ?_
    · apply Map.equal_of_apply_eq
      intro degree point
      exact (congrArg (fun map : Map Δ X => map.apply (later.apply point)) parameters).trans
        (congrArg (fun p : Γ.At degree => initial.apply p) (square.over point).symm)
    · apply Map.equal_of_apply_eq
      intro degree point
      exact (congrArg (fun map : Map Δ old.formed.total => map.apply (later.apply point)) named).trans
        (congrArg (fun p : Γ.At degree => original.name.apply p) (square.over point).symm)

section IdentitySquare

variable {A B G : Context.{u}} {first : Map A G} {later : Map B G}
  (square : FamilyMap first later (Map.identityMap G)) (cartesian : square.Lift)

private def back : FamilyMap later first (Map.identityMap G) where
  value :=
    { apply := fun value => cartesian.lift (later.apply value) value rfl
      natural := fun value sub => by
        apply cartesian.ext
        · exact (first.natural _ sub).symm.trans
            ((congrArg (fun x => G.restrict x sub) (cartesian.lift_parameter (later.apply value) value rfl)).trans
              ((later.natural value sub).trans (cartesian.lift_parameter _ _ rfl).symm))
        · exact (square.value.natural _ sub).symm.trans
            ((congrArg (fun x => B.restrict x sub) (cartesian.lift_value (later.apply value) value rfl)).trans
              (cartesian.lift_value _ _ rfl).symm) }
  over value := cartesian.lift_parameter (later.apply value) value rfl

private theorem go_back {degree : Nat} (value : B.At degree) :
    square.value.apply ((back square cartesian).value.apply value) = value :=
  cartesian.lift_value (later.apply value) value rfl

private theorem back_go {degree : Nat} (value : A.At degree) :
    (back square cartesian).value.apply (square.value.apply value) = value := by
  apply cartesian.ext
  · exact ((back square cartesian).over _).trans (square.over value)
  · exact go_back square cartesian (square.value.apply value)

private def backLift : (back square cartesian).Lift where
  lift _ value _ := square.value.apply value
  lift_parameter _ value seen := (square.over value).trans seen
  lift_value _ value _ := back_go square cartesian value
  ext _ same := by
    exact (go_back square cartesian _).symm.trans
      ((congrArg square.value.apply same).trans (go_back square cartesian _))

end IdentitySquare

/-- The native generic term of a freshly formed declaration is the
    canonical projection from its identity reindexing. -/
def hereMap (formation : TypeForm Γ) :
    FamilyMap (TypeAt.here formation).atCurrent.projection formation.formed.projection (Map.identityMap Γ) :=
  ⟨(Value.boundTerm (TypeAt.here formation)).name, Value.boundTerm_over (TypeAt.here formation)⟩

private def atIdentity : Formed Γ → Formed Γ
  | .small family => .small (family.reindex (Map.identityMap Γ))
  | .large family => .large (family.reindex (Map.identityMap Γ))

private def atIdentityMap (formation : Formed Γ) :
    FamilyMap (atIdentity formation).projection formation.projection (Map.identityMap Γ) := by
  cases formation with
  | small family => exact family.family.reindexFamilyMap (Map.identityMap Γ)
  | large family => exact family.family.reindexFamilyMap (Map.identityMap Γ)

private def atIdentityLift (formation : Formed Γ) : (atIdentityMap formation).Lift := by
  cases formation with
  | small family => exact family.family.reindexLift (Map.identityMap Γ)
  | large family => exact family.family.reindexLift (Map.identityMap Γ)

def hereLift (formation : TypeForm Γ) : (hereMap formation).Lift :=
  atIdentityLift formation.formed

variable (old : TypeForm Γ) (next : TypeForm Δ) (change : Map Δ Γ)
  (formed : FamilyMap next.formed.projection old.formed.projection change)

/-- Move between the literal declaration contexts constructed by
    `bind`, through the two native identity presentations. -/
def bindMap : FamilyMap (TypeAt.here next).atCurrent.projection (TypeAt.here old).atCurrent.projection change :=
  (hereMap next).thenFamily (formed.thenFamily (back (hereMap old) (hereLift old)))

def bindLift (cartesian : formed.Lift) : (bindMap old next change formed).Lift :=
  (hereLift next).thenLift (cartesian.thenLift (backLift (hereMap old) (hereLift old)))

/-- The fresh terms compare along the exact commuting square of the
    two declarations, at all generalized parameters. -/
theorem boundTerm_along :
    (bindMap old next change formed).value.thenMap (hereMap old).value =
      (hereMap next).value.thenMap formed.value := by
  apply Map.equal_of_apply_eq
  intro degree point
  exact go_back (hereMap old) (hereLift old) (formed.value.apply ((hereMap next).value.apply point))

theorem boundVariable_transport (cartesian : Nonempty formed.Lift) :
    BoundTransport (bindMap old next change formed).value (Value.boundVariable (TypeAt.here old))
      (Value.boundVariable (TypeAt.here next)) := by
  refine .along formed cartesian ?_ (boundTerm_along old next change formed).symm
  apply Map.equal_of_apply_eq
  intro degree point
  exact ((bindMap old next change formed).over point).symm

section LexicalScope

variable {agrees : ValueRelation.{u}} {first later : State.{u} Value}
  (scope : ScopeMap agrees first later)
  (oldFormation : TypeForm first.context) (newFormation : TypeForm later.context)
  (actual : FamilyMap newFormation.formed.projection oldFormation.formed.projection scope.change)

set_option hygiene false in
local notation "OldStep" => bind first.locals oldFormation
set_option hygiene false in
local notation "NextStep" => bind later.locals newFormation

/-- The new declaration uses its actual generic variable. Earlier
    locals use the original weakening relation in the Cartesian
    declaration square. -/
def bindScope (weakening : ScopeMap.RespectsWeakening agrees)
    (fresh : agrees (bindMap oldFormation newFormation scope.change actual).value
      (Value.boundVariable (TypeAt.here oldFormation)) (Value.boundVariable (TypeAt.here newFormation))) :
    ScopeMap agrees ⟨(OldStep).formation.total, (OldStep).locals⟩
      ⟨(NextStep).formation.total, (NextStep).locals⟩ :=
  let over := bindMap oldFormation newFormation scope.change actual
  ⟨over.value, .cons fresh ((scope.under over weakening).locals)⟩

/-- A lexical relation that recognizes the bound-value transport
    obtains the fresh-variable premise from the selected formations. -/
def bindScope_fromTransport (weakening : ScopeMap.RespectsWeakening agrees)
    (fresh : ∀ {map : Map (NextStep).formation.total (OldStep).formation.total} {left right},
      BoundTransport map left right → agrees map left right)
    (cartesian : Nonempty actual.Lift) :
    ScopeMap agrees ⟨(OldStep).formation.total, (OldStep).locals⟩
      ⟨(NextStep).formation.total, (NextStep).locals⟩ :=
  bindScope scope oldFormation newFormation actual weakening
    (fresh (boundVariable_transport oldFormation newFormation scope.change actual cartesian))

theorem bind_local_replays (weakening : ScopeMap.RespectsWeakening agrees)
    (fresh : agrees (bindMap oldFormation newFormation scope.change actual).value
      (Value.boundVariable (TypeAt.here oldFormation)) (Value.boundVariable (TypeAt.here newFormation)))
    {index : Nat} {value : Value (OldStep).formation.total} (read : (OldStep).locals[index]? = some value) :
    ∃ moved, (NextStep).locals[index]? = some moved ∧
      agrees (bindMap oldFormation newFormation scope.change actual).value value moved :=
  (bindScope scope oldFormation newFormation actual weakening fresh).locals.lookup read

end LexicalScope

section Telescope

variable {A : Presheaf.{a}} {B : Presheaf.{b}} {H : Presheaf.{c}} {K : Presheaf.{d}}
  {X : Presheaf.{e}} {Y : Presheaf.{f}} {change : Map B A}
  {first : Map H A} {later : Map K B} {oldTail : Map X H} {newTail : Map Y K}
  (head : FamilyMap later first change) (tail : FamilyMap newTail oldTail head.value)

/-- Vertically paste successive dependent binder squares. The
    resulting comparison uses the actual map on the final context. -/
def stackSquare : FamilyMap (newTail.thenMap later) (oldTail.thenMap first) change :=
  ⟨tail.value, fun point => (congrArg first.apply (tail.over point)).trans (head.over (newTail.apply point))⟩

/-- Lift first into the changed head binder and then into the
    dependent tail at that actual lifted parameter. -/
def stackLift (headLift : head.Lift) (tailLift : tail.Lift) : (stackSquare head tail).Lift where
  lift parameter value named :=
    let intermediate := headLift.lift parameter (oldTail.apply value) named
    tailLift.lift intermediate value (headLift.lift_value parameter (oldTail.apply value) named).symm
  lift_parameter parameter value named :=
    (congrArg later.apply (tailLift.lift_parameter _ value _)).trans
      (headLift.lift_parameter parameter (oldTail.apply value) named)
  lift_value parameter value named :=
    tailLift.lift_value (headLift.lift parameter (oldTail.apply value) named) value _
  ext base values := by
    apply tailLift.ext
    · apply headLift.ext base
      exact (tail.over _).symm.trans ((congrArg oldTail.apply values).trans (tail.over _))
    · exact values

end Telescope

end

end NatCubical.Glue.Sections.SignatureDeclaredVariableReplay
