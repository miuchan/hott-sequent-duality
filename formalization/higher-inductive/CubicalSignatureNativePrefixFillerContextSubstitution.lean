import CubicalSignatureNativePrefixFillerMotiveBaseChange

namespace NatCubical.Glue.Sections.SignatureNativePrefixFillerContextSubstitution

open SignatureIdentityCompiler (Context)
open SignatureNativePrefixPaths (Paths)
open SignatureNativePrefixExpressions (Shape Morphism)
open SignatureNativePrefixArityLimits (pathShape endpointMorphism pullback left right lift)
open SignatureNativePrefixFillerArities (fillers request lower argument whole upper reversedFill)
open SignatureNativePrefixFillerMotiveBaseChange (selected)
open PrincipalMatching (SortCategory)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels.RoofLocalization (Functor)

universe u x y

noncomputable section

variable {B : Context.{u}} {C : SortCategory.{x,y}}
  {carrier : Functor C (SignatureNativeDependentSorts.category B)} {P : Paths carrier}
  {S R V Q : Shape P} (over : Morphism V Q) (cap : Morphism S V) (trace : Morphism S (pathShape Q))
  (starts : cap.thenMap over = trace.thenMap (endpointMorphism Q false))
  (change : Morphism R S)

abbrev cap' := change.thenMap cap
abbrev trace' := change.thenMap trace

include starts in
theorem starts' : (cap' cap change).thenMap over = (trace' trace change).thenMap (endpointMorphism Q false) :=
  congrArg change.thenMap starts

abbrev Original := fillers over cap trace starts

abbrev Substituted := fillers over (cap' cap change) (trace' trace change) (starts' over cap trace starts change)

private abbrev oldArgument := argument over cap trace starts
private abbrev oldWhole := whole over cap trace starts
private abbrev newArgument := argument over (cap' cap change) (trace' trace change) (starts' over cap trace starts change)
private abbrev newWhole := whole over (cap' cap change) (trace' trace change) (starts' over cap trace starts change)

/-- The original retained occurrence after contextual substitution
    has the same complete filler with its substituted input. -/
def replay : Morphism (Substituted over cap trace starts change) (Original over cap trace starts) :=
  lift (request over cap trace starts) (lower over)
    ((newArgument over cap trace starts change).thenMap change) (newWhole over cap trace starts change)
    (fun _ => Map.equal_of_apply_eq fun point => point.property.symm)

theorem replay_argument :
    (replay over cap trace starts change).thenMap (oldArgument over cap trace starts) =
      (newArgument over cap trace starts change).thenMap change :=
  Morphism.ext (funext fun _ => Map.equal_of_apply_eq fun _ => rfl)

theorem replay_whole :
    (replay over cap trace starts change).thenMap (oldWhole over cap trace starts) =
      newWhole over cap trace starts change :=
  Morphism.ext (funext fun _ => Map.equal_of_apply_eq fun _ => rfl)

theorem replay_upper :
    (replay over cap trace starts change).thenMap (upper over cap trace starts) =
      upper over (cap' cap change) (trace' trace change) (starts' over cap trace starts change) :=
  Morphism.ext (funext fun _ => Map.equal_of_apply_eq fun _ => rfl)

theorem replay_reversed :
    (replay over cap trace starts change).thenMap (reversedFill over cap trace starts) =
      reversedFill over (cap' cap change) (trace' trace change) (starts' over cap trace starts change) :=
  Morphism.ext (funext fun _ => Map.equal_of_apply_eq fun _ => rfl)

abbrev Pulled := pullback change (oldArgument over cap trace starts)

/-- The context-substituted arity is the actual pullback of the original
    occurrence over its original argument projection. -/
def into : Morphism (Substituted over cap trace starts change) (Pulled over cap trace starts change) :=
  lift change (oldArgument over cap trace starts) (newArgument over cap trace starts change)
    (replay over cap trace starts change) (fun _ => rfl)

private abbrev readInput := left change (oldArgument over cap trace starts)
private abbrev readOld := right change (oldArgument over cap trace starts)

private theorem out_agrees (X : C.Obj) :
    ((readInput over cap trace starts change).map X).thenMap
      ((request over (cap' cap change) (trace' trace change) (starts' over cap trace starts change)).map X) =
    (((readOld over cap trace starts change).thenMap (oldWhole over cap trace starts)).map X).thenMap
      ((lower over).map X) :=
  Map.equal_of_apply_eq fun point =>
    (congrArg ((request over cap trace starts).map X).apply point.property.symm).trans point.val.2.property.symm

def out : Morphism (Pulled over cap trace starts change) (Substituted over cap trace starts change) :=
  lift (request over (cap' cap change) (trace' trace change) (starts' over cap trace starts change)) (lower over)
    (readInput over cap trace starts change) ((readOld over cap trace starts change).thenMap (oldWhole over cap trace starts))
    (out_agrees over cap trace starts change)

theorem into_out :
    (into over cap trace starts change).thenMap (out over cap trace starts change) = Morphism.id _ :=
  Morphism.ext (funext fun _ => Map.equal_of_apply_eq fun _ => Subtype.ext rfl)

theorem out_into :
    (out over cap trace starts change).thenMap (into over cap trace starts change) = Morphism.id _ :=
  Morphism.ext (funext fun _ => Map.equal_of_apply_eq fun point =>
    Subtype.ext (Prod.ext rfl (Subtype.ext (Prod.ext point.property.symm rfl))))

theorem into_input :
    (into over cap trace starts change).thenMap (readInput over cap trace starts change) =
      newArgument over cap trace starts change :=
  Morphism.ext (funext fun _ => Map.equal_of_apply_eq fun _ => rfl)

theorem into_old :
    (into over cap trace starts change).thenMap (readOld over cap trace starts change) =
      replay over cap trace starts change :=
  Morphism.ext (funext fun _ => Map.equal_of_apply_eq fun _ => rfl)

/-- Repeated openings re-use the original occurrence in the order of the
    actual contextual substitutions. No filler is picked at either cut. -/
theorem replay_comp {T : Shape P} (further : Morphism T R) :
    replay over cap trace starts (further.thenMap change) =
      (replay over (cap' cap change) (trace' trace change) (starts' over cap trace starts change) further).thenMap
        (replay over cap trace starts change) :=
  Morphism.ext (funext fun _ => Map.equal_of_apply_eq fun _ => Subtype.ext rfl)

theorem replay_id :
    replay over cap trace starts (Morphism.id S) = Morphism.id (Original over cap trace starts) :=
  Morphism.ext (funext fun _ => Map.equal_of_apply_eq fun _ => Subtype.ext rfl)

variable (X : C.Obj) (kan : Kan Cofibrations.original (over.map X))

/-- At a fixed model, contextual substitution checks the very same
    chosen box. Replay preserves the complete selected filler. -/
theorem selected_replay :
    (selected over (cap' cap change) (trace' trace change) (starts' over cap trace starts change) X kan).thenMap
        ((replay over cap trace starts change).map X) =
      (change.map X).thenMap (selected over cap trace starts X kan) :=
  Map.equal_of_apply_eq fun _ => Subtype.ext rfl

end
end NatCubical.Glue.Sections.SignatureNativePrefixFillerContextSubstitution
