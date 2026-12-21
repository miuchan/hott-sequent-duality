import CubicalSignatureKaposiKovacsDisplayedPositive
import CubicalSignatureKaposiKovacsDisplayedExternalSection

namespace NatCubical.Glue.Sections.SignatureKaposiKovacsDisplayedTermApplications

open SignatureIdentityCompiler (Context)
open SignatureSurface (Term MemberAt Synthesized)
open SignatureLargeFormations (Formed)
open SignatureLexicalTypeClosure (TypeForm Value)
open SignatureLargeApplication (Over)
open SignatureExternalProducts (Argument Product ProductHead)
open SignatureKaposiKovacsDisplayedPositive (PositiveData ContextualData)
open SignatureKaposiKovacsDisplayedExternal (liftMap)

universe u v w x y z

noncomputable section

/-- A displayed term reads its specific underlying term at every cube. -/
structure Witness {P : Presheaf.{v}} {A : Presheaf.{w}} {D : Presheaf.{x}} (erase : Map D A) (ordinary : Map P A) where
  name : Map P D
  reads : name.thenMap erase = ordinary

namespace Witness

variable {P : Presheaf.{v}} {Q : Presheaf.{w}} {A : Presheaf.{x}} {D : Presheaf.{y}} {D' : Presheaf.{z}}
  {erase : Map D A} {ordinary : Map P A}

def substitute (term : Witness erase ordinary) (change : Map Q P) : Witness erase (change.thenMap ordinary) :=
  ⟨change.thenMap term.name, congrArg change.thenMap term.reads⟩

def transport (term : Witness erase ordinary) {erase' : Map D' A}
    (comparison : Map D D') (commutes : comparison.thenMap erase' = erase) : Witness erase' ordinary :=
  ⟨term.name.thenMap comparison, (congrArg term.name.thenMap commutes).trans term.reads⟩

theorem equal {left right : Witness erase ordinary} (same : left.name = right.name) : left = right := by
  cases left
  cases right
  cases same
  rfl

theorem substitute_compose {R : Presheaf.{u}} (term : Witness erase ordinary)
    (first : Map Q P) (next : Map R Q) :
    (term.substitute first).substitute next = term.substitute (next.thenMap first) := rfl

end Witness

section Ordinary

variable {Γ : Presheaf.{u}} {A : Presheaf.{v}} {B : Presheaf.{w}} {P : Presheaf.{x}} {Q : Presheaf.{y}}
  {a : Map A Γ} {b : Map B A} {base : Map P Γ}

/-- The ordinary dependent evaluation uses the actual argument over the
same prefix as the function. -/
def ordinary (fn : Witness (DependentProduct.displayed a b).projection base)
    (arg : Witness a base) : Witness b arg.name := by
  have agrees := arg.reads.trans fn.reads.symm
  let value : Map P B := {
    apply := fun point => DependentProduct.evaluate (fn.name.apply point) (arg.name.apply point)
      (congrArg (fun map => map.apply point) agrees)
    natural := by
      intro d e point sub
      have named := congrArg (fun map => map.apply point) agrees
      have restricted := (a.natural (arg.name.apply point) sub).symm.trans
        (congrArg (fun value => Γ.restrict value sub) named)
      exact (DependentProduct.evaluate_natural (fn.name.apply point) (arg.name.apply point) named sub restricted).trans
        (DependentProduct.evaluate_eq (fn.name.natural point sub) (arg.name.natural point sub) restricted
          (congrArg (fun map => map.apply (P.restrict point sub)) agrees)) }
  exact ⟨value, Map.equal_of_apply_eq fun point => DependentProduct.evaluate_at (fn.name.apply point)
    (arg.name.apply point) (congrArg (fun map => map.apply point) agrees)⟩

theorem ordinary_substitute (fn : Witness (DependentProduct.displayed a b).projection base)
    (arg : Witness a base) (change : Map Q P) :
    (ordinary (fn.substitute change) (arg.substitute change)).name =
      change.thenMap (ordinary fn arg).name := rfl

end Ordinary

section Positive

variable {Γ Δ P Q : Context.{u}} {a : Fibrant.{u+1,u} Γ} {b : Formed a.family.total}
  {fn : Term Δ (Formed.product a b).total} (data : ContextualData fn) {over : Map P Δ}

def argumentOrdinary (argument : Term Δ a.family.total)
    (argOver : Over a.family.projection (PositiveData.parameter fn) argument) :
    Witness (PositiveData.ordinary fn).family.projection over := by
  let lift := a.family.reindexLift (PositiveData.parameter fn)
  let name := liftMap lift over (over.thenMap argument.name) (fun point => argOver (over.apply point))
  exact ⟨name, Map.equal_of_apply_eq fun _ => rfl⟩

theorem argument_ordinary_reads (argument : Term Δ a.family.total)
    (argOver : Over a.family.projection (PositiveData.parameter fn) argument) :
    (argumentOrdinary (over := over) argument argOver).name.thenMap (PositiveData.ordinaryValue fn) =
      over.thenMap argument.name :=
  Map.equal_of_apply_eq fun point =>
    (a.family.reindexLift (PositiveData.parameter fn)).lift_value (over.apply point)
      (argument.name.apply (over.apply point)) (argOver (over.apply point))

theorem ordinary_body_reads (argument : Term Δ a.family.total)
    (argOver : Over a.family.projection (PositiveData.parameter fn) argument) :
    (argumentOrdinary (over := over) (fn := fn) argument argOver).name.thenMap
      (PositiveData.underlyingApplication fn).name =
    over.thenMap (SignatureLargeApplication.apply (PositiveData.parameter fn) b fn (fun _ => rfl) argument argOver).name := by
  have same := argument_ordinary_reads (fn := fn) (over := over) argument argOver
  cases b <;> apply Map.equal_of_apply_eq <;> intro d point
  all_goals
    have argumentRead := congrArg (fun map => map.apply point) same
    exact DependentProduct.evaluate_eq rfl argumentRead (rfl : _ = _) (argOver (over.apply point))

def positive
    (function : Witness data.displayed.family.projection over)
    (argumentTerm : Term Δ a.family.total)
    (argOver : Over a.family.projection (PositiveData.parameter fn) argumentTerm)
    (argument : Witness data.argument.projection (argumentOrdinary (over := over) (fn := fn) argumentTerm argOver).name) :
    Witness (data.ordinaryResult)
      (over.thenMap (SignatureLargeApplication.apply (PositiveData.parameter fn) b fn (fun _ => rfl) argumentTerm argOver).name) := by
  let checked : data.DomainSection over := ⟨_, (argumentOrdinary (fn := fn) argumentTerm argOver).reads,
    argument.name, argument.reads⟩
  let f : data.FunctionSection over := ⟨function.name, function.reads⟩
  have actual := data.application_reads f checked
  exact ⟨data.apply f checked, actual.trans (ordinary_body_reads (fn := fn) argumentTerm argOver)⟩

variable (function : Witness data.displayed.family.projection over)
  (argumentTerm : Term Δ a.family.total) (argOver : Over a.family.projection (PositiveData.parameter fn) argumentTerm)
  (argument : Witness data.argument.projection (argumentOrdinary (over := over) (fn := fn) argumentTerm argOver).name)

theorem positive_substitute (change : Map Q P) :
    (positive data (over := change.thenMap over) (function.substitute change) argumentTerm argOver (argument.substitute change)).name =
      change.thenMap (positive data function argumentTerm argOver argument).name :=
  data.apply_substitute ⟨function.name, function.reads⟩
    ⟨_, (argumentOrdinary (fn := fn) argumentTerm argOver).reads, argument.name, argument.reads⟩ change

end Positive

/-- Relative external application uses a single argument context.
The supplied body is the underlying checked evaluation in that context. -/
structure ExternalFrame {Γ A B : Context.{u}} (a : Map A Γ) (b : Map B A) where
  body : Map A B
  over : body.thenMap b = Map.identityMap A

namespace ExternalFrame

variable {Γ A B P Q : Context.{u}} {a : Map A Γ} {b : Map B A} (frame : ExternalFrame a b)

abbrev Site := b.pullback (Map.identityMap A)

def site : Map A (Site (b := b)) :=
  ⟨fun point => ⟨(point, frame.body.apply point), congrArg (fun map => map.apply point) frame.over⟩,
    fun point sub => Subtype.ext (Prod.ext rfl (frame.body.natural point sub))⟩

variable (predicate : Fibrant.{u+1,v} (Site (b := b)))

abbrev pulled := predicate.reindex frame.site
abbrev result := (predicate.family.reindexFamilyMap frame.site).value.thenMap
  (predicate.family.projection.thenMap (b.pullbackForget (Map.identityMap A)))

def applyAlong {base : Map P Γ}
    (function : Witness (DependentProduct.displayed a (frame.pulled predicate).family.projection).projection base)
    (argument : Witness a base) :
    Witness (frame.result predicate) (argument.name.thenMap frame.body) := by
  let applied := ordinary function argument
  exact ⟨applied.name,
    congrArg (fun name => name.thenMap frame.body) applied.reads⟩

theorem apply_along_substitute {base : Map P Γ}
    (function : Witness (DependentProduct.displayed a (frame.pulled predicate).family.projection).projection base)
    (argument : Witness a base) (change : Map Q P) :
    (frame.applyAlong predicate (function.substitute change) (argument.substitute change)).name =
      change.thenMap (frame.applyAlong predicate function argument).name :=
  ordinary_substitute function argument change

end ExternalFrame

section External

variable {Γ Δ P Q : Context.{u}} {A : Fibrant.{u+1,u} Γ} {B : Formed A.family.total}
  (fn : Term Δ (Formed.product A B).total)

abbrev largeArgument := PositiveData.ordinary fn
abbrev largeBody := PositiveData.underlyingApplication fn

def largeFrame :
    ExternalFrame (largeArgument fn).family.projection
      (B.projection.pullbackProjection (PositiveData.ordinaryValue fn)) where
  body := ⟨fun point => ⟨(point, (largeBody fn).name.apply point),
    congrArg (fun map => map.apply point) (PositiveData.underlyingApplication_at fn)⟩,
    fun point sub => Subtype.ext (Prod.ext rfl ((largeBody fn).name.natural point sub))⟩
  over := rfl

def smallFrame {Γ : Context.{u}} (product : Product Γ) (member : MemberAt product.form.name) :
    ExternalFrame product.domain.family.projection product.codomain.family.projection :=
  ⟨product.openBody member, Map.equal_of_apply_eq (product.openBody_at member)⟩

variable {over : Map P Δ}

abbrev largeResult (predicate : Fibrant.{u+1,u+1}
    (ExternalFrame.Site (b := B.projection.pullbackProjection (PositiveData.ordinaryValue fn)))) :=
  ((largeFrame fn).result predicate).thenMap (B.projection.pullbackForget (PositiveData.ordinaryValue fn))

def large (predicate : Fibrant.{u+1,u+1}
    (ExternalFrame.Site (b := B.projection.pullbackProjection (PositiveData.ordinaryValue fn))))
    (function : Witness (DependentProduct.displayed (largeArgument fn).family.projection
      ((largeFrame fn).pulled predicate).family.projection).projection over)
    (arg : Term Δ A.family.total) (argOver : Over A.family.projection (PositiveData.parameter fn) arg) :
    Witness (largeResult fn predicate) (over.thenMap
      (SignatureLargeApplication.apply (PositiveData.parameter fn) B fn (fun _ => rfl) arg argOver).name) := by
  let native := (largeFrame fn).applyAlong predicate function (argumentOrdinary (fn := fn) arg argOver)
  exact ⟨native.name, (congrArg (fun name => name.thenMap (B.projection.pullbackForget
    (PositiveData.ordinaryValue fn))) native.reads).trans (ordinary_body_reads (fn := fn) arg argOver)⟩

theorem large_substitute {D : Context.{u}} (change : Map D P)
    (predicate : Fibrant.{u+1,u+1}
      (ExternalFrame.Site (b := B.projection.pullbackProjection (PositiveData.ordinaryValue fn))))
    (function : Witness (DependentProduct.displayed (largeArgument fn).family.projection
      ((largeFrame fn).pulled predicate).family.projection).projection over)
    (arg : Term Δ A.family.total) (argOver : Over A.family.projection (PositiveData.parameter fn) arg) :
    (large fn (over := change.thenMap over) predicate (function.substitute change) arg argOver).name =
      change.thenMap (large fn predicate function arg argOver).name := rfl

end External

section Small

variable {Γ P Q : Context.{u}} {over : Map P Γ} {product : Product Γ}
  {function : MemberAt product.form.name}

def SmallDisplay (predicate : Fibrant.{u+1,u}
    (ExternalFrame.Site (b := product.codomain.family.projection))) : Fibrant.{u+1,u} Γ :=
  SmallDisplayedProducts.fibrant product.domain ((smallFrame product function).pulled predicate)

def smallResult (predicate : Fibrant.{u+1,u}
    (ExternalFrame.Site (b := product.codomain.family.projection))) :=
  (smallFrame product function).result predicate

abbrev smallMemberRead (product : Product Γ) (arg : Argument product.domain) :=
  (SignatureLexical.decodedMap arg.term.name product.body.name).value

def small (predicate : Fibrant.{u+1,u}
    (ExternalFrame.Site (b := product.codomain.family.projection)))
    (fn : Witness (SmallDisplay (function := function) predicate).family.projection over)
    (arg : Argument product.domain) :
    Witness (smallResult (function := function) predicate)
      (over.thenMap ((product.apply function arg).term.name.thenMap (smallMemberRead product arg))) := by
  let frame := smallFrame product function
  let comparison := SmallDisplayedProducts.encodeMap product.domain.family (frame.pulled predicate).family
  let argument : Witness product.domain.family.projection over :=
    ⟨over.thenMap arg.term.name, Map.equal_of_apply_eq fun point => arg.over (over.apply point)⟩
  let native := frame.applyAlong predicate (fn.transport comparison rfl) argument
  refine ⟨native.name, native.reads.trans ?_⟩
  apply Map.equal_of_apply_eq
  intro d point
  exact (congrArg (fun name => name.apply (over.apply point)) (product.cut_executes function arg)).symm.trans
    (product.apply_reads function arg (over.apply point)).symm

theorem small_substitute (change : Map Q P) (predicate : Fibrant.{u+1,u}
    (ExternalFrame.Site (b := product.codomain.family.projection)))
    (fn : Witness (SmallDisplay (function := function) predicate).family.projection over)
    (arg : Argument product.domain) :
    (small predicate (fn.substitute change) arg).name = change.thenMap (small predicate fn arg).name :=
  rfl

end Small
end
end NatCubical.Glue.Sections.SignatureKaposiKovacsDisplayedTermApplications
