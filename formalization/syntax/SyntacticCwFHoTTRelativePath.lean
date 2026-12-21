import SyntacticCwFHoTTComprehension
import SyntacticCwFPathObjectsFromDisplays

namespace SyntacticCwF.HoTTComprehension

open NatCubical.Glue.Sections.PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels.OperationalHypercovers (Pullback)
open HoTTJudgments (identityDiagonal_typed identityHypothesis identityHypothesis_formed
  identityHypothesis_substitute substitute_projection)
open RawBinders (Expr Substitution)

theorem declarations_projection (Γ : TelescopeContext) :
    (declarations Γ.written Γ.formed).projection = forgetAll Γ :=
  forget_unique _

/-- Each well-formed context has its written display to the empty context. -/
def terminalTelescopes : TerminalTelescopes comprehension where
  empty := emptyContext
  forget := forgetAll
  unique := forget_unique
  context Γ := declarations Γ.written Γ.formed
  context_projection := declarations_projection

variable {Γ X : TelescopeContext}

abbrev endpointType (A : TypeAt Γ) : TypeAt (extend A) :=
  ⟨HoTTJudgments.weaken A.val, A.property.weaken A.property⟩

abbrev endpoints (A : TypeAt Γ) := extend (endpointType A)

abbrev pathType (A : TypeAt Γ) : TypeAt (endpoints A) :=
  ⟨identityHypothesis A.val, identityHypothesis_formed Γ.formed A.property⟩

abbrev pathContext (A : TypeAt Γ) := extend (pathType A)

def leftEndpoint (A : TypeAt Γ) : Hom (endpoints A) (extend A) := project (endpointType A)

def rightEndpoint (A : TypeAt Γ) : Hom (endpoints A) (extend A) := by
  let base := thenDo (leftEndpoint A) (project A)
  refine pair A base ⟨.var (0 : Fin (Γ.size+2)), ?_⟩
  have result := (Expr.substitute_comp (Substitution.projection Γ.size) (Substitution.projection (Γ.size+1)) A.val)
  rw [substitute_projection, substitute_projection] at result
  change HoTTJudgments.HasTerm (endpoints A).written (.var (0 : Fin (Γ.size+2)))
    (A.val.substitute ((Substitution.projection Γ.size).thenDo (Substitution.projection (Γ.size+1))))
  rw [← result]
  exact .var 0 (endpoints A).formed

theorem endpoints_commute (A : TypeAt Γ) :
    thenDo (leftEndpoint A) (project A) = thenDo (rightEndpoint A) (project A) := rfl

def endpointPair (A : TypeAt Γ) (left right : Hom X (extend A))
    (agrees : thenDo left (project A) = thenDo right (project A)) : Hom X (endpoints A) := by
  refine pair (endpointType A) left ⟨right.val (0 : Fin (Γ.size+1)), ?_⟩
  have latest : HoTTJudgments.HasTerm X.written (right.val (0 : Fin (Γ.size+1)))
      (pullType A (thenDo right (project A))).val := (member A right).property
  rw [← agrees] at latest
  change HoTTJudgments.HasTerm X.written (right.val (0 : Fin (Γ.size+1)))
    ((HoTTJudgments.weaken A.val).substitute left.val)
  rw [← substitute_projection A.val, Expr.substitute_comp]
  exact latest

theorem endpointPair_left (A : TypeAt Γ) (left right : Hom X (extend A))
    (agrees : thenDo left (project A) = thenDo right (project A)) :
    thenDo (endpointPair A left right agrees) (leftEndpoint A) = left := rfl

theorem endpointPair_right (A : TypeAt Γ) (left right : Hom X (extend A))
    (agrees : thenDo left (project A) = thenDo right (project A)) :
    thenDo (endpointPair A left right agrees) (rightEndpoint A) = right := by
  apply Subtype.ext
  funext position
  refine Fin.cases rfl (fun i => ?_) position
  exact congrFun (congrArg Subtype.val agrees) i

theorem endpoints_ext (A : TypeAt Γ) {f g : Hom X (endpoints A)}
    (left : thenDo f (leftEndpoint A) = thenDo g (leftEndpoint A))
    (right : thenDo f (rightEndpoint A) = thenDo g (rightEndpoint A)) : f = g := by
  apply Subtype.ext
  funext position
  exact Fin.cases (congrFun (congrArg Subtype.val right) 0) (congrFun (congrArg Subtype.val left)) position

/-- The ordered endpoint telescope is literally a pullback of the display along itself. -/
def endpointPullback (A : TypeAt Γ) : Pullback (D := contexts) (project A) (project A) where
  apex := endpoints A
  left := leftEndpoint A
  right := rightEndpoint A
  square := endpoints_commute A
  lift := endpointPair A
  lift_left := endpointPair_left A
  lift_right := endpointPair_right A
  unique left right agrees _ first second := endpoints_ext A (first.trans (endpointPair_left A left right agrees).symm)
    (second.trans (endpointPair_right A left right agrees).symm)

/-- The type of the last entry in the motive telescope is the identity of the
    last two coordinates, over their common prefix substitution. -/
theorem pathType_paired (A : TypeAt Γ) (left right : Hom X (extend A))
    (agrees : thenDo left (project A) = thenDo right (project A)) :
    (pullType (pathType A) (endpointPair A left right agrees)).val =
      HoTTRaw.identity (pullType A (thenDo left (project A))).val (left.val (0 : Fin (Γ.size+1))) (right.val (0 : Fin (Γ.size+1))) := by
  let prior := (Substitution.projection Γ.size).thenDo left.val
  let first := left.val (0 : Fin (Γ.size+1))
  let next := right.val (0 : Fin (Γ.size+1))
  change (identityHypothesis A.val).substitute (left.val.snoc next) = HoTTRaw.identity (A.val.substitute prior) first next
  calc
    _ = (identityHypothesis A.val).substitute ((prior.snoc first).snoc next) :=
      congrArg (fun earlier => (identityHypothesis A.val).substitute (earlier.snoc next)) (Substitution.tuple_eta left.val).symm
    _ = _ := identityHypothesis_substitute A.val prior first next

/-- The `J` telescope has the computed endpoint and diagonal maps in the typed syntax. -/
abbrev relativePath (A : TypeAt Γ) : ContextPath contexts (extend A) where
  total := pathContext A
  source := thenDo (project (pathType A)) (leftEndpoint A)
  target := thenDo (project (pathType A)) (rightEndpoint A)
  refl := ⟨HoTTRaw.identityDiagonal A.val, identityDiagonal_typed Γ.formed A.property⟩
  refl_source := by
    apply Subtype.ext
    funext position
    exact Fin.cases rfl (fun _ => rfl) position
  refl_target := by
    apply Subtype.ext
    funext position
    exact Fin.cases rfl (fun _ => rfl) position

/-- The displayed identity telescope extends the first endpoint with the second endpoint and its proof. -/
def pathSourceDisplay (A : TypeAt Γ) : Telescope comprehension (extend A) (pathContext A) :=
  @Telescope.snoc comprehension (extend A) (endpoints A)
    (@Telescope.snoc comprehension (extend A) (extend A) .empty (endpointType A)) (pathType A)

theorem pathSourceDisplay_projection (A : TypeAt Γ) : (pathSourceDisplay A).projection = (relativePath A).source := by
  rfl

end SyntacticCwF.HoTTComprehension
