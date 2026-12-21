import CubicalSignatureKaposiKovacsDisplayedTelescope
import CubicalSignatureKaposiKovacsDisplayedRules

namespace NatCubical.Glue.Sections.SignatureKaposiKovacsDisplayedUniverse

open SignatureIdentityCompiler (Context)
open SignatureSurface (Term)
open SignatureKaposiKovacsSyntax
open SignatureKaposiKovacsDisplayedTelescope
open SignatureKaposiKovacsDisplayedRules (predicatesFor predicateArgumentsFor predicateCodeFor sectionsFor)
open SignatureKaposiKovacsBinding (Fields)
open SignatureLexicalTypeClosure (TypeAt TypeForm Value)
open SignatureLargeFormations (Formed)

universe u a b x y z

variable {host : Host.{u}} (scope : Scope.{u}) {Δ Ω : Context.{u}} (over : Map Δ scope.total)

/-- The code of the generic variable obtained by checking a universe
declaration. The term keeps the original bound-variable reading. -/
noncomputable def genericCode : Term (scope.bind .universeType).total russellUniverse.{u} :=
  let term : Term (scope.bind .universeType).total (Formed.universeFamily scope.total).family.total :=
    Value.boundTerm (TypeAt.here (TypeForm.universeType (Γ := scope.total)))
  term.follow ⟨fun value => value.2, fun _ _ => rfl⟩

noncomputable def fieldCode : Map (FieldContext (TypeForm.universeType (Γ := scope.total)) over) russellUniverse.{u} :=
  ((baseProjection (TypeForm.universeType (Γ := scope.total))).pullbackForget over).thenMap (genericCode scope).name

/-- Generate the displayed universe at the actual underlying field.
It classifies predicates on the elements of the code read there. -/
noncomputable def universeDisplay : Formed (FieldContext (TypeForm.universeType (Γ := scope.total)) over) :=
  .large (predicatesFor (fieldCode scope over))

/-- Generate the corresponding family of sections of the displayed
predicate. The output family depends on the predicate itself. -/
noncomputable def universeSections : Fibrant.{u+1,u+1} (universeDisplay scope over).total :=
  sectionsFor (fieldCode scope over)

noncomputable def withUniverse (other : Rule host) : Rule host :=
  fun scope written formation =>
    match formation with
    | .universeType => fun _ {_} over => some (universeDisplay scope over)
    | selected => fun checked {_} over => other scope written selected checked over

theorem universe_exact (other : Rule host) :
    withUniverse other scope .typeUniverse .universeType (.typeUniverse scope) over =
      some (universeDisplay scope over) :=
  rfl

theorem variable_exact :
    RawTerm.code host (scope.bind .universeType) (.variable 0) = some (genericCode scope) := rfl

theorem point_type_exact :
    RawType.elaborate host (scope.bind .universeType) (.decode (.variable 0)) =
      some (.decoded (genericCode scope)) := rfl

/-- A change of the previously displayed record leaves the source
field, and therefore its actual Russell code, unchanged. -/
noncomputable def fieldChange (change : Map Ω Δ) :
    Map (FieldContext (TypeForm.universeType (Γ := scope.total)) (change.thenMap over))
      (FieldContext (TypeForm.universeType (Γ := scope.total)) over) where
  apply point := ⟨(change.apply point.val.1, point.val.2), point.property⟩
  natural point sub := Subtype.ext (Prod.ext (change.natural point.val.1 sub) rfl)

theorem fieldCode_change (change : Map Ω Δ) :
    (fieldChange scope over change).thenMap (fieldCode scope over) = fieldCode scope (change.thenMap over) :=
  Map.equal_of_apply_eq fun _ => rfl

theorem generate_head (other : Rule host) {rest : RawSignature}
    (tail : Fields host (scope.bind .universeType) rest)
    (display : DisplayedFields tail (fieldErase (universeDisplay scope over)))
    (success : generate (withUniverse other) tail (fieldErase (universeDisplay scope over)) = some display) :
    generate (withUniverse other) (Fields.extend .universeType (.typeUniverse scope) tail) over =
      some (.extend (universeDisplay scope over) display) := by
  simp only [generate, universe_exact, success, Option.map_some]

section Point

private noncomputable abbrev pointType := TypeForm.decoded (genericCode scope)

private noncomputable abbrev PointContext :=
  FieldContext (pointType scope) (fieldErase (universeDisplay scope over))

noncomputable def readPoint : Map (PointContext scope over) Russell.decoded.{u}.total :=
  let elements := Russell.decodeFibrant (genericCode scope).name
  let toElements := (elements.family.reindexFamilyMap (Map.identityMap _)).value
  let forget := (baseProjection (pointType scope)).pullbackForget (fieldErase (universeDisplay scope over))
  forget.thenMap (toElements.thenMap (Russell.decoded.reindexFamilyMap (genericCode scope).name).value)

private theorem readPoint_matches {d : Nat} (point : (PointContext scope over).At d) :
    ((readPoint scope over).apply point).1 =
      (fieldCode scope over).apply ((predicatesFor (fieldCode scope over)).family.projection.apply point.val.1) :=
  congrArg (genericCode scope).name.apply point.property

/-- Assemble a natural map into a Cartesian display from its parameter
map and value map in the original display. -/
def liftMap {A : Presheaf.{a}} {B : Presheaf.{b}} {X : Presheaf.{x}} {Y : Presheaf.{y}} {Z : Presheaf.{z}}
    {localProjection : Map A X}
    {originalProjection : Map B Y} {change : Map X Y}
    {cartesian : FamilyMap localProjection originalProjection change} (lift : cartesian.Lift)
    (parameter : Map Z X) (value : Map Z B)
    (over : ∀ {d} (z : Z.At d), originalProjection.apply (value.apply z) = change.apply (parameter.apply z)) : Map Z A where
  apply z := lift.lift (parameter.apply z) (value.apply z) (over z)
  natural z sub := by
    apply lift.ext
    · exact (localProjection.natural _ sub).symm.trans
        ((congrArg (fun p => X.restrict p sub) (lift.lift_parameter _ _ _)).trans
          ((parameter.natural z sub).trans (lift.lift_parameter _ _ _).symm))
    · exact (cartesian.value.natural _ sub).symm.trans
        ((congrArg (fun p => B.restrict p sub) (lift.lift_value _ _ _)).trans
          ((value.natural z sub).trans (lift.lift_value _ _ _).symm))

section PredicateArgument

variable {Γ : Context.{u}} (code : Map Γ russellUniverse.{u})
  (prior : Map Ω (predicatesFor code).family.total) (read : Map Ω Russell.decoded.{u}.total)
  (overCode : ∀ {d} (point : Ω.At d), (read.apply point).1 =
    code.apply ((predicatesFor code).family.projection.apply (prior.apply point)))

private noncomputable abbrev predicateBaseMap :=
  (Russell.decodeFibrant code).family.reindexFamilyMap (predicatesFor code).family.projection

private noncomputable def decodeArgument : Map Ω (Russell.decodeFibrant code).family.total :=
  liftMap (Russell.decoded.reindexLift code) (prior.thenMap (predicatesFor code).family.projection) read overCode

noncomputable def predicateArgument : Map Ω (predicateArgumentsFor code).family.total :=
  liftMap ((Russell.decodeFibrant code).family.reindexLift (predicatesFor code).family.projection)
    prior (decodeArgument code prior read overCode) (fun _ => rfl)

noncomputable def readPredicateArgument : Map (predicateArgumentsFor code).family.total Russell.decoded.{u}.total :=
  (predicateBaseMap code).value.thenMap ((Russell.decoded.reindexFamilyMap code).value)

theorem predicateArgument_parameter {d : Nat} (point : Ω.At d) :
    ((predicateArgument code prior read overCode).apply point).1 = prior.apply point := rfl

theorem predicateArgument_reads {d : Nat} (point : Ω.At d) :
    (readPredicateArgument code).apply ((predicateArgument code prior read overCode).apply point) = read.apply point := by
  have first := ((Russell.decodeFibrant code).family.reindexLift (predicatesFor code).family.projection).lift_value
    (prior.apply point) ((decodeArgument code prior read overCode).apply point) rfl
  have next := (Russell.decoded.reindexLift code).lift_value
    ((predicatesFor code).family.projection.apply (prior.apply point)) (read.apply point) (overCode point)
  exact (congrArg (Russell.decoded.reindexFamilyMap code).value.apply first).trans next

theorem readPredicateArgument_injective {d : Nat} {first next : (predicateArgumentsFor code).family.total.At d}
    (parameters : first.1 = next.1)
    (same : (readPredicateArgument code).apply first = (readPredicateArgument code).apply next) : first = next := by
  apply ((Russell.decodeFibrant code).family.reindexLift (predicatesFor code).family.projection).ext parameters
  apply (Russell.decoded.reindexLift code).ext _ same
  exact congrArg (predicatesFor code).family.projection.apply parameters

end PredicateArgument

/-- Recover the argument of the actual chosen predicate from the
generic point in the next source declaration. Both lifts use the
displayed pullback of the corresponding decoded family. -/
noncomputable def pointArgument :
    Map (PointContext scope over) (predicateArgumentsFor (fieldCode scope over)).family.total :=
  let code := fieldCode scope over
  let predicates := predicatesFor code
  let prior : Map (PointContext scope over) predicates.family.total :=
    (baseProjection (pointType scope)).pullbackProjection (fieldErase (universeDisplay scope over))
  predicateArgument code prior (readPoint scope over) (readPoint_matches scope over)

theorem pointArgument_reads {d : Nat} (point : (PointContext scope over).At d) :
    (readPredicateArgument (fieldCode scope over)).apply ((pointArgument scope over).apply point) =
      (readPoint scope over).apply point :=
  predicateArgument_reads _ _ _ (readPoint_matches scope over) point

/-- The display of the generic point is the selected predicate
evaluated at that exact point, decoded with its chosen composition. -/
noncomputable def pointDisplay : Formed (PointContext scope over) :=
  .small (Russell.decodeFibrant ((pointArgument scope over).thenMap (predicateCodeFor (fieldCode scope over))))

/-- The signature of a sort and one point, with its checked fields. -/
noncomputable def sortAndPoint :
    Fields host scope [.typeUniverse, .decode (.variable 0)] :=
  .extend .universeType (.typeUniverse scope)
    (.extend (pointType scope) (.decode (variable_exact (host := host) scope)) (.empty _))

theorem checked_sort_and_point :
    checkSignature host scope [.typeUniverse, .decode (.variable 0)] =
      some (sortAndPoint (host := host) scope).finish :=
  (sortAndPoint (host := host) scope).checks

theorem readback_sort_and_point :
    SignatureKaposiKovacsBinding.readback host scope [.typeUniverse, .decode (.variable 0)] =
      some (sortAndPoint (host := host) scope) := rfl

/-- Actual displayed data for a freely declared sort and a point of
that sort. Neither field needs a supplied display rule. -/
noncomputable def displaySortAndPoint : DisplayedFields (sortAndPoint (host := host) scope) over :=
  .extend (universeDisplay scope over) (.extend (pointDisplay scope over) (.empty _))

end Point

end NatCubical.Glue.Sections.SignatureKaposiKovacsDisplayedUniverse
