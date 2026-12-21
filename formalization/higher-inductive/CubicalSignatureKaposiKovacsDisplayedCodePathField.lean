import CubicalSignatureKaposiKovacsDisplayedCodeIdentityCompiler
import CubicalSignatureKaposiKovacsDisplayedGeneralCodeMotiveJ
import CubicalSignatureKaposiKovacsDisplayedOlderApplication
import CubicalSignatureKaposiKovacsDisplayedTraceSuffix

namespace NatCubical.Glue.Sections.SignatureKaposiKovacsDisplayedCodePathField

open BasedIdentity (PointedFamily)
open BoundSides (CubeSub)
open SignatureIdentityCompiler (Context CodeIdentity)
open SignatureKaposiKovacsSyntax (Host Scope RawTerm)
open SignatureSurface (Term LargePathAt Synthesized)
open ConstructorIdentityIntegration (NamedLine)
open SignatureKaposiKovacsDisplayedLocalCodes (CheckedCode CodeWitness Locals)
open SignatureKaposiKovacsDisplayedProductRecursion (ValueOver)
open SignatureKaposiKovacsDisplayedRules (displayedIdentity predicatesFor)
open SignatureLargeFormations (Formed)
open SignatureKaposiKovacsDisplayedVaryingJ
  (binder displayedPointed liftedEndpoint liftedPoint liftedPoint_predicate liftedPoint_projects
   promote promotedPoint promoteWitness readPointPredicate relativeCode relativePointed universalPredicates)
open SignatureKaposiKovacsDisplayedGeneralCodeMotive (PathInput codePathArguments openedDisplay openedErase)

universe u v w

noncomputable section

variable {host : Host.{u}} {scope : Scope.{u}} {P : Context.{u}} {over : Map P scope.total}
  {source : RawTerm} (domain : CheckedCode host over source)

/-- A whole predicate cube at each parameter, with the lower end fixed by the checked code. -/
structure PredicateLine where
  cube : ∀ {d : Nat}, P.At d → (universalPredicates.{u}).family.total.At (d + 1)
  natural : ∀ {d e : Nat} (point : P.At d) (sub : CubeSub d e),
    (universalPredicates.{u}).family.total.restrict (cube point) sub.lift = cube (P.restrict point sub)
  lower : ∀ {d : Nat} (point : P.At d),
    (universalPredicates.{u}).family.total.restrict (cube point) (CubeSub.close false) =
      (promotedPoint domain).apply point

namespace PredicateLine

variable {domain} (line : PredicateLine domain)

private def pack {d : Nat} (point : P.At d) : (displayedPointed domain).total.At (d + 1) :=
  ⟨⟨P.restrict point CubeSub.weaken, (line.cube point).1⟩, (line.cube point).2⟩

private theorem pack_lower {d : Nat} (point : P.At d) :
    (displayedPointed domain).total.restrict (line.pack point) (CubeSub.close false) =
      (liftedPoint domain).apply point := by
  have first := restrict_weaken_close P point false
  have rest := line.lower point
  change (⟨⟨P.restrict (P.restrict point CubeSub.weaken) (CubeSub.close false),
      ((universalPredicates.{u}).family.total.restrict (line.cube point) (CubeSub.close false)).1⟩,
      ((universalPredicates.{u}).family.total.restrict (line.cube point) (CubeSub.close false)).2⟩ :
      (displayedPointed domain).total.At d) = (liftedPoint domain).apply point
  rw [first, rest]
  apply ((universalPredicates.{u}).family.reindexLift (relativeCode domain)).ext
  · change (⟨point, ((promotedPoint domain).apply point).1⟩ : (relativePointed domain).total.At d) = _
    refine Eq.trans ?_ (liftedPoint_projects domain point).symm
    change (⟨point, ((promotedPoint domain).apply point).1⟩ : (relativePointed domain).total.At d) =
      ⟨point, (over.thenMap domain.code.name).apply point⟩
    exact congrArg (fun code => (⟨point, code⟩ :
      (relativePointed domain).total.At d))
      (congrArg (fun map => map.apply point) domain.witness.over)
  · exact (liftedPoint_predicate domain point).symm

private theorem pack_natural {d e : Nat} (point : P.At d) (sub : CubeSub d e) :
    (displayedPointed domain).total.restrict (line.pack point) sub.lift = line.pack (P.restrict point sub) := by
  have first := restrict_weaken_lift P point sub
  have rest := line.natural point sub
  change (⟨⟨P.restrict (P.restrict point CubeSub.weaken) sub.lift,
      ((universalPredicates.{u}).family.total.restrict (line.cube point) sub.lift).1⟩,
      ((universalPredicates.{u}).family.total.restrict (line.cube point) sub.lift).2⟩ :
      (displayedPointed domain).total.At (e + 1)) = line.pack (P.restrict point sub)
  rw [first, rest]
  rfl

/-- The displayed argument uses the original parameter and the entire predicate cube. -/
def opened : Map P (openedDisplay domain) where
  apply point := ⟨point, line.pack point, rfl, line.pack_lower point⟩
  natural point sub := PointedFamily.Based.equal rfl (line.pack_natural point sub)

theorem opened_path {d : Nat} (point : P.At d) :
    (readPointPredicate domain).apply ((line.opened.apply point).path) = line.cube point := by
  rfl

theorem opened_upper {d : Nat} (point : P.At d) :
    (readPointPredicate domain).apply (line.opened.apply point).endpoint =
      (universalPredicates.{u}).family.total.restrict (line.cube point) (CubeSub.close true) := by
  exact ((readPointPredicate domain).natural _ _).trans
    (congrArg (fun cube => (universalPredicates.{u}).family.total.restrict cube (CubeSub.close true))
      (line.opened_path point))

/-- Projection is determined by the actual full native path and its parameter. -/
theorem opened_projects (native : Map scope.total (binder domain).scope)
    (overNative : ∀ {d : Nat} (point : scope.total.At d), (native.apply point).parameter = point)
    (codeCube : ∀ {d : Nat} (point : P.At d), (line.cube point).1 = (native.apply (over.apply point)).path.2) :
    line.opened.thenMap (openedErase domain) = over.thenMap native := by
  apply Map.equal_of_apply_eq
  intro d point
  apply PointedFamily.Based.equal (overNative (over.apply point)).symm
  apply Sigma.ext
  · exact ((over.natural point CubeSub.weaken).symm.trans (congrArg (fun x => scope.total.restrict x CubeSub.weaken)
      (overNative (over.apply point)).symm)).trans (native.apply (over.apply point)).along.symm
  · exact heq_of_eq (codeCube point)

end PredicateLine

section Promotion

open SignatureKaposiKovacsDisplayedInfinitaryCodes (abstractWitness)
open SignatureKaposiKovacsDisplayedVaryingJ
  (apply_universal_body evaluateUniversal evaluateUniversal_promote promote_evaluation universalBody)

private abbrev universalTotal := (universalPredicates.{u}).family.total
private abbrev universalProjection := (universalPredicates.{u}).family.projection

private theorem predicateMaps_equal {X : Context.{u}} {first next : Map X (universalTotal.{u})}
    (codes : first.thenMap (universalProjection.{u}) = next.thenMap (universalProjection.{u}))
    (evaluated : ∀ {d : Nat} (point : X.At d) (arg : Russell.decoded.{u}.total.At d)
      (early : arg.1 = (first.apply point).1) (later : arg.1 = (next.apply point).1),
      DependentProduct.evaluate (first.apply point) arg early = DependentProduct.evaluate (next.apply point) arg later) :
    first = next := by
  apply Map.equal_of_apply_eq
  intro d point
  have code : (first.apply point).1 = (next.apply point).1 := congrArg (fun map => map.apply point) codes
  refine Sigma.ext code (DependentProduct.Section.dependent_ext code ?_)
  intro e sub arg early later
  have earlyAt : arg.1 = ((universalTotal.{u}).restrict (first.apply point) sub).1 := early
  have laterAt : arg.1 = ((universalTotal.{u}).restrict (next.apply point) sub).1 := later
  have earlyValue : DependentProduct.evaluate ((universalTotal.{u}).restrict (first.apply point) sub) arg earlyAt =
      (first.apply point).2.apply sub arg early :=
    (first.apply point).2.congruent (fun name valuation => by rw [cube_right_identity]) arg _ _
  have laterValue : DependentProduct.evaluate ((universalTotal.{u}).restrict (next.apply point) sub) arg laterAt =
      (next.apply point).2.apply sub arg later :=
    (next.apply point).2.congruent (fun name valuation => by rw [cube_right_identity]) arg _ _
  have earlyNatural := first.natural point sub
  have laterNatural := next.natural point sub
  have firstResult := DependentProduct.evaluate_eq earlyNatural rfl earlyAt (earlyAt.trans (congrArg Sigma.fst earlyNatural))
  have nextResult := DependentProduct.evaluate_eq laterNatural rfl laterAt (laterAt.trans (congrArg Sigma.fst laterNatural))
  exact earlyValue.symm.trans (firstResult.trans ((evaluated (X.restrict point sub) arg _ _).trans
    (nextResult.symm.trans laterValue)))

/-- Rebasing a checked predicate at a new concrete presentation and then promoting
    it gives exactly the same universal predicate, including all restrictions. -/
theorem promote_rebase {X Y : Context.{u}} {actual : Map X russellUniverse.{u}}
    (witness : CodeWitness actual) (codes : Map Y russellUniverse.{u}) (parameter : Map X Y)
    (aligned : parameter.thenMap codes = actual) :
    (witness.rebase codes parameter aligned).thenMap (promote codes).value = promoteWitness witness := by
  let prior := witness.rebase codes parameter aligned
  let ordinary := Russell.decodeFibrant codes
  let pulled := ordinary.reindex parameter
  let atParameter := pulled.family.projection
  let read := (ordinary.family.reindexFamilyMap parameter).value.thenMap (Russell.decoded.reindexFamilyMap codes).value
  have readFits : read.thenMap Russell.decoded.projection = atParameter.thenMap actual :=
    congrArg atParameter.thenMap aligned
  have exactRead := evaluateUniversal_promote witness atParameter read readFits
  have before : (prior.thenMap (promote codes).value).thenMap (universalProjection.{u}) = actual :=
    (congrArg (fun map => map.thenMap codes) (witness.rebase_at codes parameter aligned)).trans aligned
  apply predicateMaps_equal (before.trans witness.over.symm)
  intro d point arg oldAt newAt
  have oldCode : arg.1 = codes.apply (parameter.apply point) := oldAt.trans
    (congrArg (fun map : Map X Y => codes.apply (map.apply point)) (witness.rebase_at codes parameter aligned))
  let native := (Russell.decoded.reindexLift codes).lift (parameter.apply point) arg oldCode
  have nativeAt : native.1 = parameter.apply point :=
    (Russell.decoded.reindexLift codes).lift_parameter (parameter.apply point) arg oldCode
  let element := (ordinary.family.reindexLift parameter).lift point native nativeAt
  have elementAt : atParameter.apply element = point :=
    (ordinary.family.reindexLift parameter).lift_parameter point native nativeAt
  have nativeRead : (Russell.decoded.reindexFamilyMap codes).value.apply native = arg :=
    (Russell.decoded.reindexLift codes).lift_value (parameter.apply point) arg oldCode
  have elementRead : (ordinary.family.reindexFamilyMap parameter).value.apply element = native :=
    (ordinary.family.reindexLift parameter).lift_value point native nativeAt
  have nameMatches : native.1 = (prior.apply point).1 := nativeAt.trans
    (congrArg (fun map => map.apply point) (witness.rebase_at codes parameter aligned)).symm
  have priorEvaluates := promote_evaluation codes (prior.apply point) native nameMatches
  have result := witness.rebase_evaluates codes parameter aligned element
    ((congrArg Sigma.fst elementRead).trans (nameMatches.trans (congrArg (fun value => (prior.apply value).1) elementAt.symm)))
  have readNative : DependentProduct.evaluate ((prior.thenMap (promote codes).value).apply point)
        ((Russell.decoded.reindexFamilyMap codes).value.apply native) (congrArg codes.apply nameMatches) =
      DependentProduct.evaluate ((prior.thenMap (promote codes).value).apply point) arg oldAt :=
    DependentProduct.evaluate_eq rfl nativeRead _ oldAt
  have oldResult : (DependentProduct.evaluate ((prior.thenMap (promote codes).value).apply point) arg oldAt).2 =
      (DependentProduct.evaluate (prior.apply point) native nameMatches).2 :=
    (congrArg Sigma.snd readNative).symm.trans priorEvaluates
  have rebased : (DependentProduct.evaluate (prior.apply point) native nameMatches).2 =
      (witness.rebaseBody codes parameter aligned).apply element := by
    exact (congrArg Sigma.snd (DependentProduct.evaluate_eq (congrArg prior.apply elementAt.symm) elementRead.symm _ _)).trans result
  have evaluation : (witness.rebaseBody codes parameter aligned).apply element =
      (DependentProduct.evaluate ((promoteWitness witness).apply point) arg newAt).2 := by
    have computed := (congrArg (fun map => map.apply element) exactRead).symm
    have samePredicate := congrArg (promoteWitness witness).apply elementAt
    have sameArgument : read.apply element = arg :=
      (congrArg (Russell.decoded.reindexFamilyMap codes).value.apply elementRead).trans nativeRead
    have atFirst := (congrArg Sigma.fst sameArgument).trans (newAt.trans (congrArg Sigma.fst samePredicate).symm)
    exact computed.trans (congrArg Sigma.snd (DependentProduct.evaluate_eq samePredicate sameArgument atFirst newAt))
  apply Sigma.ext
  · exact (DependentProduct.evaluate_at ((prior.thenMap (promote codes).value).apply point) arg oldAt).trans
      (DependentProduct.evaluate_at ((promoteWitness witness).apply point) arg newAt).symm
  · exact heq_of_eq (oldResult.trans (rebased.trans evaluation))

/-- Abstracting a whole universal predicate and promoting it back reproduces
    its original dependent function, including its actual generalized arguments. -/
theorem promote_abstractUniversal {X : Context.{u}} (code : Map X russellUniverse.{u})
    (values : Map X (universalTotal.{u}))
    (names : values.thenMap (universalProjection.{u}) = code) :
    promoteWitness (abstractWitness code (universalBody code values names)) = values := by
  let witness := abstractWitness code (universalBody code values names)
  apply predicateMaps_equal (witness.over.trans names.symm)
  let ordinary := Russell.decodeFibrant code
  let parameter := ordinary.family.projection
  let original := (Russell.decoded.reindexFamilyMap code).value
  have fits : original.thenMap Russell.decoded.projection = parameter.thenMap code := rfl
  have compare := (evaluateUniversal_promote witness parameter original fits).trans
    (apply_universal_body code values names parameter original fits)
  intro d point arg before after
  have atCode : arg.1 = code.apply point := after.trans (congrArg (fun map => map.apply point) names)
  let element := (Russell.decoded.reindexLift code).lift point arg atCode
  have elementAt : parameter.apply element = point := (Russell.decoded.reindexLift code).lift_parameter point arg atCode
  have read : original.apply element = arg := (Russell.decoded.reindexLift code).lift_value point arg atCode
  have fromLeft := congrArg (promoteWitness witness).apply elementAt
  have fromRight := congrArg values.apply elementAt
  have early : (original.apply element).1 = ((parameter.thenMap (promoteWitness witness)).apply element).1 :=
    (congrArg Sigma.fst read).trans (before.trans (congrArg Sigma.fst fromLeft).symm)
  have late : (original.apply element).1 = ((parameter.thenMap values).apply element).1 :=
    (congrArg Sigma.fst read).trans (after.trans (congrArg Sigma.fst fromRight).symm)
  have across : (DependentProduct.evaluate ((parameter.thenMap (promoteWitness witness)).apply element)
        (original.apply element) early).2 =
      (DependentProduct.evaluate ((parameter.thenMap values).apply element) (original.apply element) late).2 :=
    congrArg (fun map => map.apply element) compare
  have left := congrArg Sigma.snd (DependentProduct.evaluate_eq fromLeft read early before)
  have right := congrArg Sigma.snd (DependentProduct.evaluate_eq fromRight read late after)
  apply Sigma.ext
  · exact (DependentProduct.evaluate_at ((promoteWitness witness).apply point) arg before).trans
      (DependentProduct.evaluate_at (values.apply point) arg after).symm
  · exact heq_of_eq (left.symm.trans (across.trans right))

end Promotion

section FieldGeometry

open SignatureKaposiKovacsDisplayedRelativeIdentity (liftProof_parameter)

variable {initial : Scope.{u}} {D Q : Context.{u}} (prior : Map D initial.total)
  (first next : Term initial.total russellUniverse.{u})
  (coordinate : ValueOver (.codeIdentity first next) prior Q)
  (left : CodeWitness (prior.thenMap first.name)) (right : CodeWitness (prior.thenMap next.name))

private abbrev identity : CodeIdentity initial.total := ⟨first.name, next.name⟩

private def witnesses (side : Bool) : CodeWitness (prior.thenMap
    (SignatureKaposiKovacsDisplayedCodeIdentityCompiler.endpointCode (identity first next) side)) :=
  match side with
  | false => left
  | true => right

private abbrev ends := SignatureKaposiKovacsDisplayedCodeIdentityCompiler.ends prior (identity first next)
  (witnesses prior first next left right)

private abbrev fieldFamily := SignatureKaposiKovacsDisplayedCodeIdentityCompiler.display prior first next coordinate left right

/-- The compiler's displayed field stores a predicate path over the entire selected native proof. -/
def predicateCube {d : Nat} (entry : (fieldFamily prior first next coordinate left right).total.At d) :
    (universalPredicates.{u}).family.total.At (d + 1) :=
  (promote (SignatureKaposiKovacsDisplayedCodeIdentityCompiler.relativeCode prior)).value.apply entry.2.value

theorem predicateCube_natural {d e : Nat} (entry : (fieldFamily prior first next coordinate left right).total.At d)
    (sub : CubeSub d e) :
    (universalPredicates.{u}).family.total.restrict (predicateCube prior first next coordinate left right entry) sub.lift =
      predicateCube prior first next coordinate left right ((fieldFamily prior first next coordinate left right).total.restrict entry sub) := by
  let code := SignatureKaposiKovacsDisplayedCodeIdentityCompiler.relativeCode prior
  let line := SignatureKaposiKovacsDisplayedCodeIdentityCompiler.line prior (identity first next)
  let path := SignatureKaposiKovacsDisplayedCodeIdentityCompiler.proof prior first next coordinate
  let source := displayedIdentity line (predicatesFor code) (ends prior first next left right)
  let read := (source.family.reindexFamilyMap path).value
  have carried := congrArg (fun cube : source.family.total.At e => cube.2.value) (read.natural entry sub)
  exact ((promote code).value.natural entry.2.value sub.lift).trans (congrArg (promote code).value.apply carried)

/-- Projecting the promoted predicate cube recovers the native code at every cube coordinate. -/
theorem predicateCube_native {d : Nat} (entry : (fieldFamily prior first next coordinate left right).total.At d) :
    (predicateCube prior first next coordinate left right entry).1 = ((coordinate.value.apply entry.1).2.value).2 := by
  let code := SignatureKaposiKovacsDisplayedCodeIdentityCompiler.relativeCode prior
  have underlying := (promote code).over entry.2.value
  have follows := congrArg code.apply entry.2.atLine
  have native := congrArg (fun m => (m.apply entry.1).2.value.2)
    (SignatureKaposiKovacsDisplayedCodeIdentityCompiler.proof_exact prior first next coordinate)
  exact underlying.trans (follows.trans native)

/-- Closing either face retains the actual lifted endpoint used by the field compiler. -/
theorem predicateCube_face {d : Nat} (entry : (fieldFamily prior first next coordinate left right).total.At d)
    (side : Bool) :
    (universalPredicates.{u}).family.total.restrict (predicateCube prior first next coordinate left right entry)
      (CubeSub.close side) =
      (promote (SignatureKaposiKovacsDisplayedCodeIdentityCompiler.relativeCode prior)).value.apply
        (((ends prior first next left right).lift side).apply (coordinate.prior.apply entry.1)) := by
  let promoted := (promote (SignatureKaposiKovacsDisplayedCodeIdentityCompiler.relativeCode prior)).value
  have parameter := congrArg (fun m => m.apply entry.1)
    (liftProof_parameter prior (Formed.universeFamily initial.total) (identity first next).line (fun _ => rfl)
      coordinate.prior coordinate.value (fun point => congrArg (fun m => m.apply point) coordinate.agrees))
  exact (promoted.natural entry.2.value (CubeSub.close side)).trans
    (congrArg promoted.apply ((entry.2.endpoint side).trans
      (congrArg ((ends prior first next left right).lift side).apply parameter)))

/-- The two endpoints are exactly the original checked predicates after
    promotion, even when their concrete code presentations differ. -/
theorem predicateCube_face_promoted {d : Nat} (entry : (fieldFamily prior first next coordinate left right).total.At d)
    (side : Bool) :
    (universalPredicates.{u}).family.total.restrict (predicateCube prior first next coordinate left right entry)
      (CubeSub.close side) = (promoteWitness (witnesses prior first next left right side)).apply (coordinate.prior.apply entry.1) := by
  refine (predicateCube_face prior first next coordinate left right entry side).trans ?_
  exact congrArg (fun map => map.apply (coordinate.prior.apply entry.1))
    (promote_rebase (witnesses prior first next left right side)
      (SignatureKaposiKovacsDisplayedCodeIdentityCompiler.relativeCode prior)
      ((SignatureKaposiKovacsDisplayedCodeIdentityCompiler.line prior (identity first next)).endpoint side)
      (SignatureKaposiKovacsDisplayedCodeIdentityCompiler.endpoint_code prior (identity first next) side))

end FieldGeometry

section Declaration

open SignatureLexicalTypeClosure (TypeAt TypeForm Value)
open SignatureKaposiKovacsBinding (Fields)
open SignatureKaposiKovacsDisplayedTelescope (DisplayedFields basePrefix baseProjection fieldErase)
open SignatureKaposiKovacsDisplayedProductRecursion (Recipe fieldValue)
open SignatureKaposiKovacsDisplayedLocalCompiler (CodeIdentities OtherCodes compileField evaluatedCode Step)
open SignatureKaposiKovacsDisplayedCodeIdentityCompiler (display fromCodes)
open SignatureKaposiKovacsDisplayedCompilationTrace (FieldSuffix)
open SignatureKaposiKovacsDisplayedOlderApplication (carryTerm carry_term_name carry_over carries_bound)
open SignatureLargeApplication (Over codePathLine)

/-- The selected field provides a proof read from the actual written variable,
    together with its full displayed path above the same underlying native cube. -/
structure DeclaredPath (proofSource : RawTerm) where
  native : NamedLine scope.total russellUniverse.{u}
  checked : (RawTerm.elaborate host scope proofSource).bind Value.eraseCore =
    some (.codePath native.codeIdentity ⟨Term.named native.codeProof, fun _ => rfl⟩)
  cube : ∀ {d : Nat}, P.At d → (universalPredicates.{u}).family.total.At (d + 1)
  natural : ∀ {d e : Nat} (point : P.At d) (sub : CubeSub d e),
    (universalPredicates.{u}).family.total.restrict (cube point) sub.lift = cube (P.restrict point sub)
  nativeCube : ∀ {d : Nat} (point : P.At d), (cube point).1 = native.value (over.apply point)
  face : Bool → Map P (universalPredicates.{u}).family.total
  atFace : ∀ {d : Nat} (point : P.At d) (side : Bool),
    (universalPredicates.{u}).family.total.restrict (cube point) (CubeSub.close side) = (face side).apply point

section ScopeChange

open SignatureLargeApplication (weakenTerm)

private theorem namedLine_equal {X : Presheaf.{v}} {Y : Presheaf.{w}} {first next : NamedLine X Y}
    (values : @first.value = @next.value) (ends : first.endpoint = next.endpoint) : first = next := by
  cases first
  cases next
  cases values
  cases ends
  rfl

private theorem largeLine_codeProof {X : Context.{u}} (line : NamedLine X russellUniverse.{u}) :
    SignatureLexical.largeLine line.codeIdentity ⟨Term.named line.codeProof, fun _ => rfl⟩ = line := by
  apply namedLine_equal
  · rfl
  · funext side
    cases side <;> rfl

private theorem codePathLine_weaken {X Y Z : Context.{u}} (native : Map Y X) (parameter : Map X Z)
    (type : CodeIdentity Z) (term : Term X type.family.total) (atParameter : Over type.family.projection parameter term) :
    codePathLine (native.thenMap parameter) type (weakenTerm native term) (fun point => atParameter (native.apply point)) =
      (codePathLine parameter type term atParameter).substitute native := by
  apply namedLine_equal
  · rfl
  · funext side
    cases side <;> rfl

/-- Lexical weakening of an erased full code path agrees with substitution of that actual line. -/
theorem eraseCore_weaken_path {X Y : Context.{u}} (native : Map Y X) (value : Value X)
    (line : NamedLine X russellUniverse.{u})
    (read : value.eraseCore = some (.codePath line.codeIdentity ⟨Term.named line.codeProof, fun _ => rfl⟩)) :
    let shifted := line.substitute native
    (value.weaken native).eraseCore = some (.codePath shifted.codeIdentity ⟨Term.named shifted.codeProof, fun _ => rfl⟩) := by
  have sourced := congrArg (fun term => term.map (SignatureLexical.weaken native)) read
  have sameRead : (some (.codePath line.codeIdentity ⟨Term.named line.codeProof, fun _ => rfl⟩) : Option (Synthesized X)).map
      (SignatureLexical.weaken native) =
      some (.codePath (line.substitute native).codeIdentity ⟨Term.named (line.substitute native).codeProof, fun _ => rfl⟩) := by
    change some (let displayed := (SignatureLexical.largeLine line.codeIdentity ⟨Term.named line.codeProof, fun _ => rfl⟩).substitute native
      Synthesized.codePath displayed.codeIdentity ⟨Term.named displayed.codeProof, fun _ => rfl⟩) = _
    rw [largeLine_codeProof]
  refine Eq.trans ?_ (sourced.trans sameRead)
  cases value with
  | core entry => rfl
  | bound descriptor term atParameter =>
    rcases descriptor with ⟨base, formation, parameter⟩
    cases formation with
    | universeType | decoded _ | inductiveProduct _ _ | externalProduct _ _ =>
      cases read
    | codeIdentity first next =>
      let type : CodeIdentity base := ⟨first.name, next.name⟩
      let original := codePathLine parameter type term atParameter
      let actual := codePathLine (native.thenMap parameter) type (weakenTerm native term)
        (fun point => atParameter (native.apply point))
      change some (.codePath actual.codeIdentity ⟨Term.named actual.codeProof, fun _ => rfl⟩) =
        some (let displayed := (SignatureLexical.largeLine original.codeIdentity
          ⟨Term.named original.codeProof, fun _ => rfl⟩).substitute native
          Synthesized.codePath displayed.codeIdentity ⟨Term.named displayed.codeProof, fun _ => rfl⟩)
      rw [largeLine_codeProof]
      exact congrArg (fun displayed : NamedLine Y russellUniverse =>
        some (Synthesized.codePath displayed.codeIdentity ⟨Term.named displayed.codeProof, fun _ => rfl⟩))
        (codePathLine_weaken native parameter type term atParameter)

namespace DeclaredPath

variable {host : Host.{u}} {initial next : Scope.{u}} {P Q : Context.{u}}
  {over : Map P initial.total} {newOver : Map Q next.total}
  {source : RawTerm} (path : DeclaredPath (host := host) (over := over) source)
  (native : Map next.total initial.total) (shown : Map Q P)
  (square : shown.thenMap over = newOver.thenMap native)

/-- Carry an already read proof to an exactly rechecked spelling through a commuting scope change. -/
def reindex {written : RawTerm}
    (checked : let line := path.native.substitute native
      (RawTerm.elaborate host next written).bind Value.eraseCore =
        some (.codePath line.codeIdentity ⟨Term.named line.codeProof, fun _ => rfl⟩)) :
    DeclaredPath (host := host) (over := newOver) written where
  native := path.native.substitute native
  checked := checked
  cube point := path.cube (shown.apply point)
  natural point sub := (path.natural (shown.apply point) sub).trans (congrArg (fun entry => path.cube entry) (shown.natural point sub))
  nativeCube point := (path.nativeCube (shown.apply point)).trans
    (congrArg (fun entry => path.native.value entry) (congrArg (fun map => map.apply point) square))
  face side := shown.thenMap (path.face side)
  atFace point side := path.atFace (shown.apply point) side

end DeclaredPath

end ScopeChange

section Application

variable {host : Host.{u}} {initial current : Scope.{u}} {P Q R : Context.{u}}
  {over : Map P initial.total} {erase : Map R current.total}
  {source : RawTerm} {first next : Term initial.total russellUniverse.{u}}
  (coordinate : ValueOver (.codeIdentity first next) over Q)
  (left : CodeWitness (over.thenMap first.name)) (right : CodeWitness (over.thenMap next.name))
  (change : Map current.total initial.total) (term : Term current.total (CodeIdentity.mk first.name next.name).family.total)
  (atChange : Over (CodeIdentity.mk first.name next.name).family.projection change term)
  (accepted : RawTerm.elaborate host current source =
    some (.bound (⟨initial.total, .codeIdentity first next, change⟩ : TypeAt current.total) term atChange))
  (selected : Map R (display over first next coordinate left right).total)
  (reads : selected.thenMap ((display over first next coordinate left right).projection.thenMap coordinate.value) =
    erase.thenMap term.name)

/-- Recover a full native and displayed code identity from any saturated checked cursor.
    The same evaluator handles a bare variable and a chain of actual applications. -/
def appliedPath : DeclaredPath (host := host) (over := erase) source := by
  let identity : CodeIdentity initial.total := ⟨first.name, next.name⟩
  let family := display over first next coordinate left right
  let line := codePathLine change identity term atChange
  let parameter := (selected.thenMap family.projection).thenMap coordinate.prior
  let face : Bool → Map R (universalPredicates.{u}).family.total
    | false => parameter.thenMap (promoteWitness left)
    | true => parameter.thenMap (promoteWitness right)
  refine ⟨line, ?_, fun point => predicateCube over first next coordinate left right (selected.apply point),
    ?_, ?_, face, ?_⟩
  · rw [accepted]
    rfl
  · intro d e point sub
    exact (predicateCube_natural over first next coordinate left right (selected.apply point) sub).trans
      (congrArg (predicateCube over first next coordinate left right) (selected.natural point sub))
  · intro d point
    exact (predicateCube_native over first next coordinate left right (selected.apply point)).trans
      (congrArg (fun map => (map.apply point).2.value.2) reads)
  · intro d point side
    cases side <;> exact predicateCube_face_promoted over first next coordinate left right (selected.apply point) _


end Application

section Terminal

variable {host : Host.{u}} {scope : Scope.{u}} {P Q : Context.{u}} {over : Map P scope.total}
  {rawFirst rawNext : RawTerm} {first next : Term scope.total russellUniverse.{u}}
  (firstRead : RawTerm.code host scope rawFirst = some first)
  (nextRead : RawTerm.code host scope rawNext = some next)
  (coordinate : ValueOver (.codeIdentity first next) over Q)

/-- The actual accepted field uses the canonical display of the chosen endpoint witnesses. -/
structure CanonicalDisplay (actual : Formed Q) where
  left : CodeWitness (over.thenMap first.name)
  right : CodeWitness (over.thenMap next.name)
  exact : actual = display over first next coordinate left right

def CanonicalDisplay.check (other : OtherCodes host) (locals : Locals host over) (actual : Formed Q) :
    Option (CanonicalDisplay coordinate actual) := by
  classical
  exact do
    let before ← evaluatedCode other locals firstRead
    let after ← evaluatedCode other locals nextRead
    if agrees : actual = display over first next coordinate before after then
      return ⟨before, after, agrees⟩
    else none

/-- An arbitrary identity callback retains its actual chosen display. Applicative path
    extraction is enabled only when that display rechecks as the canonical one. -/
def readTerminal (other : OtherCodes host) (identities : CodeIdentities host) (locals : Locals host over) :
    Option ((actual : Formed Q) × Option (CanonicalDisplay coordinate actual)) :=
  (identities firstRead nextRead locals coordinate).map fun actual =>
    ⟨actual, CanonicalDisplay.check firstRead nextRead coordinate other locals actual⟩

theorem readTerminal_erases (other : OtherCodes host) (identities : CodeIdentities host) (locals : Locals host over) :
    (readTerminal firstRead nextRead coordinate other identities locals).map Sigma.fst =
      identities firstRead nextRead locals coordinate := by
  unfold readTerminal
  simp [Option.map_map, Function.comp_def]

theorem readTerminal_replays (other : OtherCodes host) (locals : Locals host over)
    {left : CodeWitness (over.thenMap first.name)} {right : CodeWitness (over.thenMap next.name)}
    (readLeft : evaluatedCode other locals firstRead = some left)
    (readRight : evaluatedCode other locals nextRead = some right) :
    readTerminal firstRead nextRead coordinate other (fromCodes other) locals =
      some ⟨display over first next coordinate left right, some ⟨left, right, rfl⟩⟩ := by
  unfold readTerminal CanonicalDisplay.check fromCodes
  simp [readLeft, readRight]


namespace CanonicalDisplay

variable {current : Scope.{u}} {R : Context.{u}} {erase : Map R current.total} {source : RawTerm}
  {actual : Formed Q} {coordinate} (known : CanonicalDisplay coordinate actual)
  (change : Map current.total scope.total) (term : Term current.total (CodeIdentity.mk first.name next.name).family.total)
  (atChange : Over (CodeIdentity.mk first.name next.name).family.projection change term)
  (accepted : RawTerm.elaborate host current source =
    some (.bound (⟨scope.total, .codeIdentity first next, change⟩ : TypeAt current.total) term atChange))
  (selected : Map R actual.total)
  (reads : selected.thenMap (actual.projection.thenMap coordinate.value) = erase.thenMap term.name)

/-- Extract the native and displayed code path from an actual family already checked to be canonical. -/
def appliedPath : DeclaredPath (host := host) (over := erase) source := by
  obtain ⟨left, right, exactFamily⟩ := known
  subst actual
  exact SignatureKaposiKovacsDisplayedCodePathField.appliedPath coordinate left right change term atChange accepted selected reads

end CanonicalDisplay

end Terminal

variable {initial : Scope.{u}} {D : Context.{u}} (prior : Map D initial.total)
  (first next : Term initial.total russellUniverse.{u})
  (left : CodeWitness (prior.thenMap first.name)) (right : CodeWitness (prior.thenMap next.name))

private abbrev formation := TypeForm.codeIdentity first next

private abbrev displayed := fieldFamily prior first next (fieldValue (formation first next) prior) left right

variable {rest : List SignatureKaposiKovacsSyntax.RawType}
  (tail : Fields host (initial.bind (formation first next)) rest)
  (shown : DisplayedFields tail (fieldErase (displayed prior first next left right)))

/-- Read the witnessed code-identity variable through its actual written suffix. -/
def declared : DeclaredPath (host := host) (over := shown.total.erase) (.variable rest.length) := by
  let formed := formation first next
  let coordinate := fieldValue formed prior
  let term := Value.boundTerm (TypeAt.here formed)
  let carried := carryTerm tail term
  let parameters := (basePrefix tail).thenMap (baseProjection formed)
  let proofOver : Over (identity first next).family.projection parameters carried :=
    carry_over tail (Value.boundTerm_over (TypeAt.here formed))
  refine appliedPath coordinate left right parameters carried proofOver ?_ shown.total.previous ?_
  · have accepted := carries_bound tail formed (baseProjection formed) term
      (Value.boundTerm_over (TypeAt.here formed)) (index := 0) rfl
    rw [Nat.zero_add] at accepted
    exact accepted
  · have value := congrArg (fun map => map.thenMap term.name) shown.prefix_commutes
    exact value.trans (congrArg shown.total.erase.thenMap (carry_term_name tail term).symm)

/-- The lower predicate is the selected code witness pulled through the actual suffix. -/
theorem declared_face_lower : (declared prior first next left right tail shown).face false =
    (shown.total.previous.thenMap (SignatureKaposiKovacsDisplayedTelescope.fieldPrefix
      (displayed prior first next left right))).thenMap (promoteWitness left) := rfl

/-- The upper predicate is the selected code witness pulled through the actual suffix. -/
theorem declared_face_upper : (declared prior first next left right tail shown).face true =
    (shown.total.previous.thenMap (SignatureKaposiKovacsDisplayedTelescope.fieldPrefix
      (displayed prior first next left right))).thenMap (promoteWitness right) := rfl

private def selectedIdentityField {initial : Scope.{u}} {D : Context.{u}} {prior : Map D initial.total}
    (locals : SignatureKaposiKovacsDisplayedLocalCodes.Locals host prior)
    {first next : Term initial.total russellUniverse.{u}}
    (left : Option (CodeWitness (prior.thenMap first.name))) (right : Option (CodeWitness (prior.thenMap next.name))) :
    Option (Step (host := host) (formation first next) prior) := do
  let before ← left
  let after ← right
  let family := displayed prior first next before after
  return ⟨family, locals.bind family none⟩

private def readSelectedIdentity {initial : Scope.{u}} {D : Context.{u}} {prior : Map D initial.total}
    (locals : SignatureKaposiKovacsDisplayedLocalCodes.Locals host prior)
    {first next : Term initial.total russellUniverse.{u}}
    (left : Option (CodeWitness (prior.thenMap first.name))) (right : Option (CodeWitness (prior.thenMap next.name)))
    (step : Step (host := host) (formation first next) prior)
    (accepted : selectedIdentityField locals left right = some step)
    {rest : SignatureKaposiKovacsSyntax.RawSignature} (tail : Fields host (initial.bind (formation first next)) rest)
    (shown : DisplayedFields tail (fieldErase step.family)) :
    Option (DeclaredPath (host := host) (over := shown.total.erase) (.variable rest.length)) :=
  match left, right with
  | some before, some after => by
    have same := Option.some.inj accepted
    cases same
    exact some (declared prior first next before after tail shown)
  | _, _ => none

private def readFromRecipe (other : OtherCodes host) {initial : Scope.{u}} {D : Context.{u}}
    {prior : Map D initial.total} (locals : SignatureKaposiKovacsDisplayedLocalCodes.Locals host prior)
    {written : SignatureKaposiKovacsSyntax.RawType} {type : TypeForm initial.total}
    (recipe : Recipe host initial written type) (step : Step (host := host) type prior)
    (accepted : compileField other (fromCodes other) locals recipe = some step)
    {rest : SignatureKaposiKovacsSyntax.RawSignature} (tail : Fields host (initial.bind type) rest)
    (shown : DisplayedFields tail (fieldErase step.family)) :
    Option (DeclaredPath (host := host) (over := shown.total.erase) (.variable rest.length)) :=
  match recipe, step, accepted, tail, shown with
  | .identity readsFirst readsNext, step, accepted, tail, shown =>
    readSelectedIdentity locals (evaluatedCode other locals readsFirst) (evaluatedCode other locals readsNext) step
      (by
        change (fromCodes other readsFirst readsNext locals (fieldValue _ prior)).map
          (fun family => (⟨family, locals.bind family none⟩ : Step _ _)) = some step at accepted
        cases firstRead : evaluatedCode other locals readsFirst <;>
          cases nextRead : evaluatedCode other locals readsNext <;>
          simpa only [selectedIdentityField, fromCodes, firstRead, nextRead, Option.bind_eq_bind,
            Option.bind_none, Option.bind_some, Option.pure_def, Option.map_none, Option.map_some] using accepted)
      tail shown
  | _, _, _, _, _ => none

variable (other : OtherCodes host) {current : Scope.{u}} {R : Context.{u}} {erase : Map R current.total}
  (reference : FieldSuffix other (fromCodes other) current R erase)

/-- Only a declaration compiled by the actual code-identity reader supplies this path. -/
def readDeclared : Option (DeclaredPath (host := host) (over := erase) (.variable reference.rest.length)) := by
  rcases reference with ⟨field, rest, tail, shown, nativeEnd, displayedEnd, erasure⟩
  cases nativeEnd
  cases displayedEnd
  cases erasure
  rcases field with ⟨initial, D, prior, locals, written, type, source, step, accepted⟩
  exact readFromRecipe other locals (Recipe.ofDerives source) step accepted tail shown

/-- A particular accepted code-identity field is opened using the actual checked endpoint witnesses. -/
theorem readDeclared_replays {initial : Scope.{u}} {D : Context.{u}} {prior : Map D initial.total}
    (locals : SignatureKaposiKovacsDisplayedLocalCodes.Locals host prior)
    {rawFirst rawNext : RawTerm} {first next : Term initial.total russellUniverse.{u}}
    (sourceFirst : RawTerm.code host initial rawFirst = some first)
    (sourceNext : RawTerm.code host initial rawNext = some next)
    {left : CodeWitness (prior.thenMap first.name)} {right : CodeWitness (prior.thenMap next.name)}
    (chosenFirst : evaluatedCode other locals sourceFirst = some left)
    (chosenNext : evaluatedCode other locals sourceNext = some right)
    (accepted : compileField other (fromCodes other) locals
      (Recipe.ofDerives (SignatureKaposiKovacsSyntax.RawType.Derives.codeIdentity sourceFirst sourceNext)) =
      some ⟨displayed prior first next left right, locals.bind (displayed prior first next left right) none⟩)
    {rest : SignatureKaposiKovacsSyntax.RawSignature}
    (tail : Fields host (initial.bind (formation first next)) rest)
    (shown : DisplayedFields tail (fieldErase (displayed prior first next left right))) :
    readDeclared other
      (⟨⟨initial, D, prior, locals, .codeIdentity rawFirst rawNext, formation first next, .codeIdentity sourceFirst sourceNext,
        ⟨displayed prior first next left right, locals.bind (displayed prior first next left right) none⟩, accepted⟩,
        rest, tail, shown, rfl, rfl, HEq.rfl⟩ : FieldSuffix other (fromCodes other) tail.finish shown.total.context shown.total.erase) =
      some (declared prior first next left right tail shown) := by
  have recipe : Recipe.ofDerives (SignatureKaposiKovacsSyntax.RawType.Derives.codeIdentity sourceFirst sourceNext) =
      Recipe.identity sourceFirst sourceNext := eq_of_heq (Recipe.source_unique _ _)
  have selected (read : Recipe host initial (.codeIdentity rawFirst rawNext) (formation first next))
      (same : read = Recipe.identity sourceFirst sourceNext)
      (success : compileField other (fromCodes other) locals read =
        some ⟨displayed prior first next left right, locals.bind (displayed prior first next left right) none⟩) :
      readFromRecipe other locals read _ success tail shown = some (declared prior first next left right tail shown) := by
    subst read
    simp only [readFromRecipe]
    have selections (readLeft : Option (CodeWitness (prior.thenMap first.name)))
        (readRight : Option (CodeWitness (prior.thenMap next.name)))
        (sameLeft : readLeft = some left) (sameRight : readRight = some right)
        (compiled : selectedIdentityField locals readLeft readRight =
          some ⟨displayed prior first next left right, locals.bind (displayed prior first next left right) none⟩) :
        readSelectedIdentity locals readLeft readRight _ compiled tail shown = some (declared prior first next left right tail shown) := by
      subst readLeft
      subst readRight
      rfl
    exact selections _ _ chosenFirst chosenNext _
  exact selected _ recipe accepted

end Declaration

section Input

private theorem argument_code_cube {X : Context.{u}}
    (start reached : Term X russellUniverse.{u}) (type : CodeIdentity X) (proof : LargePathAt type)
    (low : type.first = start.name) (high : type.next = reached.name)
    {d : Nat} (point : X.At d) :
    ((codePathArguments start reached type proof low high).identity.apply point).path.2 =
      (proof.term.name.apply point).2.value.2 := by
  cases type
  cases start
  cases reached
  cases low
  cases high
  rfl

namespace DeclaredPath

variable {proofSource endpointSource : RawTerm} (path : DeclaredPath (host := host) (over := over) proofSource)
  (endpoint : CheckedCode host over endpointSource)

/-- Build the general eliminator input by checking the two actual native endpoints
    and the point predicate at the lower endpoint. The whole path is retained. -/
def toInput (lower : host.identity.converts path.native.codeIdentity.first domain.code.name)
    (upper : host.identity.converts path.native.codeIdentity.next endpoint.code.name)
    (sameLower : path.face false = promotedPoint domain) : PathInput domain endpoint proofSource := by
  let proof : LargePathAt path.native.codeIdentity := ⟨Term.named path.native.codeProof, fun _ => rfl⟩
  let line : PredicateLine domain :=
    ⟨path.cube, path.natural, fun point => (path.atFace point false).trans (congrArg (fun map => map.apply point) sameLower)⟩
  let arguments := codePathArguments domain.code endpoint.code path.native.codeIdentity proof
    (host.identity.sound lower) (host.identity.sound upper)
  refine ⟨path.native.codeIdentity, proof, path.checked, lower, upper, line.opened, ?_⟩
  apply line.opened_projects arguments.identity (fun point => arguments.parameter_at point)
  intro d point
  exact (path.nativeCube point).trans (argument_code_cube domain.code endpoint.code path.native.codeIdentity proof
    (host.identity.sound lower) (host.identity.sound upper) (over.apply point)).symm

/-- The upper face of the actual displayed substitution carries exactly
    the selected endpoint predicate. -/
theorem toInput_upper (lower : host.identity.converts path.native.codeIdentity.first domain.code.name)
    (upper : host.identity.converts path.native.codeIdentity.next endpoint.code.name)
    (sameLower : path.face false = promotedPoint domain) (sameUpper : path.face true = promotedPoint endpoint) :
    (path.toInput domain endpoint lower upper sameLower).displayed.thenMap (liftedEndpoint domain) = promotedPoint endpoint := by
  apply Map.equal_of_apply_eq
  intro d point
  let line : PredicateLine domain :=
    ⟨path.cube, path.natural, fun entry => (path.atFace entry false).trans (congrArg (fun map => map.apply entry) sameLower)⟩
  exact (line.opened_upper point).trans ((path.atFace point true).trans (congrArg (fun map => map.apply point) sameUpper))

/-- The recovered actual proof can be consumed when both its written endpoints
    and both displayed predicates match the selected code readings. -/
def checkInput : Option (PathInput domain endpoint proofSource) := by
  classical
  exact if lower : host.identity.converts path.native.codeIdentity.first domain.code.name then
    if upper : host.identity.converts path.native.codeIdentity.next endpoint.code.name then
      if same : path.face false = promotedPoint domain then
        if path.face true = promotedPoint endpoint then some (path.toInput domain endpoint lower upper same)
        else none
      else none
    else none
  else none

theorem checkInput_replays (lower : host.identity.converts path.native.codeIdentity.first domain.code.name)
    (upper : host.identity.converts path.native.codeIdentity.next endpoint.code.name)
    (sameLower : path.face false = promotedPoint domain) (sameUpper : path.face true = promotedPoint endpoint) :
    path.checkInput domain endpoint = some (path.toInput domain endpoint lower upper sameLower) := by
  unfold checkInput
  rw [dite_eq_left lower, dite_eq_left upper, dite_eq_left sameLower, ite_eq_left sameUpper]

end DeclaredPath

end Input

end
end NatCubical.Glue.Sections.SignatureKaposiKovacsDisplayedCodePathField
