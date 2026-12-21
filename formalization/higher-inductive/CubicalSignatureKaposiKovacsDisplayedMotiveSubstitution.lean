import CubicalSignatureKaposiKovacsDisplayedGeneralMotive
import CubicalSignatureKaposiKovacsDisplayedGeneralCodeMotive
import CubicalSignatureKaposiKovacsDisplayedMemberWeakening
import CubicalSignatureKaposiKovacsDisplayedLiftedMemberChange
import CubicalSignatureKaposiKovacsDisplayedCodeJPathSpecialization

namespace NatCubical.Glue.Sections

open SignatureIdentityCompiler (Context)
open SignatureKaposiKovacsSyntax (Host Scope RawTerm)
open SignatureKaposiKovacsDisplayedLocalCodes (CheckedCode)
open SignatureKaposiKovacsDisplayedDecodedSpine (Reading)
open SignatureKaposiKovacsDisplayedSmallIdentity (LiftedMember)
open SignatureKaposiKovacsDisplayedTermIdentity (BasedRead)
open SignatureKaposiKovacsDisplayedVaryingJ (universalPredicates evaluateUniversal evaluate_universal_agrees promoted_recheck)
open SignatureKaposiKovacsDisplayedCodeWeakening (recheck recheck_name)
open SignatureLexicalTypeClosure (Value)
open BasedIdentity (PointedMap)

universe u

noncomputable section

private theorem evaluate_precompose {P Q : Context.{u}} (change : Map Q P)
    (predicate : Map P (universalPredicates.{u}).family.total)
    (member : Map P Russell.decoded.{u}.total)
    (fits : member.thenMap Russell.decoded.projection = predicate.thenMap (universalPredicates.{u}).family.projection) :
    evaluateUniversal (change.thenMap predicate) (change.thenMap member) (congrArg change.thenMap fits) =
      change.thenMap (evaluateUniversal predicate member fits) :=
  Map.equal_of_apply_eq fun _ => rfl

private theorem specialization_change {P Q : Context.{u}} (change : Map Q P)
    {oldPredicate : Map P (universalPredicates.{u}).family.total}
    {newPredicate : Map Q (universalPredicates.{u}).family.total}
    {oldMember : Map P Russell.decoded.{u}.total} {newMember : Map Q Russell.decoded.{u}.total}
    {oldFits : oldMember.thenMap Russell.decoded.projection = oldPredicate.thenMap (universalPredicates.{u}).family.projection}
    {newFits : newMember.thenMap Russell.decoded.projection = newPredicate.thenMap (universalPredicates.{u}).family.projection}
    {oldCode : Map P russellUniverse.{u}} {newCode : Map Q russellUniverse.{u}}
    (oldReads : oldCode = evaluateUniversal oldPredicate oldMember oldFits)
    (newReads : newCode = evaluateUniversal newPredicate newMember newFits)
    (predicate : newPredicate = change.thenMap oldPredicate)
    (member : newMember = change.thenMap oldMember) :
    newCode = change.thenMap oldCode :=
  newReads.trans ((evaluate_universal_agrees predicate member newFits (congrArg change.thenMap oldFits)).trans
    ((evaluate_precompose change oldPredicate oldMember oldFits).trans (congrArg change.thenMap oldReads.symm)))

namespace SignatureKaposiKovacsDisplayedGeneralMotive

open SignatureKaposiKovacsDisplayedDerivedJ (binder displayedPointed)
open SignatureKaposiKovacsDisplayedProofMotive (opened eraseOpening)

variable {host : Host.{u}} {scope nextScope : Scope.{u}} {P Q : Context.{u}}
  {over : Map P scope.total} {nextOver : Map Q nextScope.total}
  {domainSource pointSource bodySource methodSource nextDomainSource nextPointSource nextBodySource nextMethodSource : RawTerm}
  {domain : CheckedCode host over domainSource} {nextDomain : CheckedCode host nextOver nextDomainSource}
  {point : LiftedMember over domain.code domain.witness host pointSource}
  {nextPoint : LiftedMember nextOver nextDomain.code nextDomain.witness host nextPointSource}
  {body : CheckedCode host (scope := opened domain point) (eraseOpening domain point) bodySource}
  {nextBody : CheckedCode host (scope := opened nextDomain nextPoint) (eraseOpening nextDomain nextPoint) nextBodySource}
  {method : Reading host over methodSource} {nextMethod : Reading host nextOver nextMethodSource}
  {parameter : Map Q P} (change : PointedMap (displayedPointed nextDomain nextPoint) (displayedPointed domain point) parameter)
  (predicates : shownCode nextDomain nextPoint nextBody = change.basedMap.thenMap (shownCode domain point body))
  (ordinary : nextMethod.universal = parameter.thenMap method.universal)

include change predicates ordinary in
/-- A change of the actual pointed opening transports the motive's
    specialization at reflexivity on the same underlying method value. -/
theorem method_code_change (native : BasedRead host scope (binder domain point) bodySource methodSource)
    (nextNative : BasedRead host nextScope (binder nextDomain nextPoint) nextBodySource nextMethodSource) :
    methodCode nextDomain nextPoint nextBody nextNative = parameter.thenMap (methodCode domain point body native) := by
  have atReflexivity : (displayedPointed nextDomain nextPoint).reflexivity.thenMap change.basedMap =
      parameter.thenMap (displayedPointed domain point).reflexivity :=
    Map.equal_of_apply_eq fun entry => change.refl entry
  have atPredicate : (displayedPointed nextDomain nextPoint).reflexivity.thenMap (shownCode nextDomain nextPoint nextBody) =
      parameter.thenMap ((displayedPointed domain point).reflexivity.thenMap (shownCode domain point body)) :=
    (congrArg (displayedPointed nextDomain nextPoint).reflexivity.thenMap predicates).trans
      (congrArg (fun map => map.thenMap (shownCode domain point body)) atReflexivity)
  exact specialization_change parameter (method_code_evaluates domain point body method native)
    (method_code_evaluates nextDomain nextPoint nextBody nextMethod nextNative) atPredicate ordinary

/-- The method comparison for a member motive survives a pointed change
    that carries the motive and both coordinates of the selected method. -/
def Checked.changeMotive (selected : Checked domain point body method)
    (nextNative : BasedRead host nextScope (binder nextDomain nextPoint) nextBodySource nextMethodSource)
    (displayed : nextMethod.displayedCode = parameter.thenMap method.displayedCode) :
    Checked nextDomain nextPoint nextBody nextMethod :=
  ⟨nextNative, displayed.trans ((congrArg parameter.thenMap selected.compatible).trans
    (method_code_change change predicates ordinary selected.native nextNative).symm)⟩

/-- Use the actual code recheck in the opened scope and the actual
    weakened method in the original scope. The two scope projections
    determine the new displayed method comparison. -/
def Checked.recheckMotive (selected : Checked domain point body method)
    (nativeChange : Map nextScope.total scope.total) (square : parameter.thenMap over = nextOver.thenMap nativeChange)
    (openedNative : Map (opened nextDomain nextPoint).total (opened domain point).total)
    (openedSquare : change.basedMap.thenMap (eraseOpening domain point) = (eraseOpening nextDomain nextPoint).thenMap openedNative)
    (bodyRechecked : recheck openedNative change.basedMap openedSquare body nextBodySource = some nextBody)
    (methodRechecked : RawTerm.elaborate host nextScope nextMethodSource = some (Value.weaken nativeChange method.lexical))
    (nextNative : BasedRead host nextScope (binder nextDomain nextPoint) nextBodySource nextMethodSource) :
    Checked nextDomain nextPoint nextBody (method.weaken nativeChange parameter square methodRechecked) :=
  Checked.changeMotive change (promoted_recheck openedNative change.basedMap openedSquare body nextBody bodyRechecked)
    (method.weaken_universal nativeChange parameter square methodRechecked) selected nextNative rfl

section Sources

open SignatureKaposiKovacsDisplayedScopedEvaluation (CompatibleMember)
open SignatureKaposiKovacsDisplayedRecursiveArgument (Source)

variable {originalPoint : Reading host over pointSource} (start : CompatibleMember domain originalPoint)
  (nativeChange : Map nextScope.total scope.total) (shown : Map Q P)
  (square : shown.thenMap over = nextOver.thenMap nativeChange)
  (startCode : recheck nativeChange shown square domain nextDomainSource = some nextDomain)
  (startMember : RawTerm.elaborate host nextScope nextPointSource = some (Value.weaken nativeChange originalPoint.lexical))
  (converted : Source (originalPoint.weaken nativeChange shown square startMember) nextDomain.code (Map.identityMap nextScope.total))

private abbrev movedPoint := (start.weaken nativeChange shown square startCode startMember converted).lifted
private abbrev nativeOpeningChange := (start.weakenNativePointedChange nativeChange shown square startCode startMember converted).basedMap
private abbrev shownOpeningChange := start.weakenPointedChange nativeChange shown square startCode startMember converted

/-- The two source rechecks at the point determine both opened maps.
    They preserve the method comparison for any body rechecked there. -/
def Checked.weakenSources
    {body : CheckedCode host (scope := opened domain start.lifted) (eraseOpening domain start.lifted) bodySource}
    (selected : Checked domain start.lifted body method)
    {nextBody : CheckedCode host
      (scope := opened nextDomain (movedPoint start nativeChange shown square startCode startMember converted))
      (eraseOpening nextDomain (movedPoint start nativeChange shown square startCode startMember converted)) nextBodySource}
    (readBody : recheck (nativeOpeningChange start nativeChange shown square startCode startMember converted)
      (shownOpeningChange start nativeChange shown square startCode startMember converted).basedMap
      (start.weaken_opened_commutes nativeChange shown square startCode startMember converted) body nextBodySource = some nextBody)
    (readMethod : RawTerm.elaborate host nextScope nextMethodSource = some (Value.weaken nativeChange method.lexical))
    (native : BasedRead host nextScope (binder nextDomain (movedPoint start nativeChange shown square startCode startMember converted))
      nextBodySource nextMethodSource) :
    Checked nextDomain (movedPoint start nativeChange shown square startCode startMember converted) nextBody
      (method.weaken nativeChange shown square readMethod) :=
  Checked.recheckMotive (shownOpeningChange start nativeChange shown square startCode startMember converted)
    selected nativeChange square (nativeOpeningChange start nativeChange shown square startCode startMember converted)
    (start.weaken_opened_commutes nativeChange shown square startCode startMember converted) readBody readMethod native

end Sources

end SignatureKaposiKovacsDisplayedGeneralMotive

namespace SignatureKaposiKovacsDisplayedGeneralCodeMotive

open SignatureKaposiKovacsDisplayedVaryingJ (binder displayedPointed)

variable {host : Host.{u}} {scope nextScope : Scope.{u}} {P Q : Context.{u}}
  {over : Map P scope.total} {nextOver : Map Q nextScope.total}
  {domainSource bodySource methodSource nextDomainSource nextBodySource nextMethodSource : RawTerm}
  {domain : CheckedCode host over domainSource} {nextDomain : CheckedCode host nextOver nextDomainSource}
  {body : CheckedCode host (scope := openedScope domain) (openedErase domain) bodySource}
  {nextBody : CheckedCode host (scope := openedScope nextDomain) (openedErase nextDomain) nextBodySource}
  {method : Reading host over methodSource} {nextMethod : Reading host nextOver nextMethodSource}
  {parameter : Map Q P} (change : PointedMap (displayedPointed nextDomain) (displayedPointed domain) parameter)
  (predicates : shownCode nextDomain nextBody = change.basedMap.thenMap (shownCode domain body))
  (ordinary : nextMethod.universal = parameter.thenMap method.universal)

include change predicates ordinary in
/-- The same substitution law holds at a universe motive's actual
    reflexivity section, including when the original witness is rebased. -/
theorem method_code_change (native : BasedRead host scope (binder domain) bodySource methodSource)
    (nextNative : BasedRead host nextScope (binder nextDomain) nextBodySource nextMethodSource) :
    methodCode nextDomain nextBody nextNative = parameter.thenMap (methodCode domain body native) := by
  have atReflexivity : (displayedPointed nextDomain).reflexivity.thenMap change.basedMap =
      parameter.thenMap (displayedPointed domain).reflexivity :=
    Map.equal_of_apply_eq fun entry => change.refl entry
  have atPredicate : (displayedPointed nextDomain).reflexivity.thenMap (shownCode nextDomain nextBody) =
      parameter.thenMap ((displayedPointed domain).reflexivity.thenMap (shownCode domain body)) :=
    (congrArg (displayedPointed nextDomain).reflexivity.thenMap predicates).trans
      (congrArg (fun map => map.thenMap (shownCode domain body)) atReflexivity)
  exact specialization_change parameter (method_code_evaluates domain body method native)
    (method_code_evaluates nextDomain nextBody nextMethod nextNative) atPredicate ordinary

def Checked.changeMotive (selected : Checked domain body method)
    (nextNative : BasedRead host nextScope (binder nextDomain) nextBodySource nextMethodSource)
    (displayed : nextMethod.displayedCode = parameter.thenMap method.displayedCode) :
    Checked nextDomain nextBody nextMethod :=
  ⟨nextNative, displayed.trans ((congrArg parameter.thenMap selected.compatible).trans
    (method_code_change change predicates ordinary selected.native nextNative).symm)⟩

def Checked.recheckMotive (selected : Checked domain body method)
    (nativeChange : Map nextScope.total scope.total) (square : parameter.thenMap over = nextOver.thenMap nativeChange)
    (openedNative : Map (openedScope nextDomain).total (openedScope domain).total)
    (openedSquare : change.basedMap.thenMap (openedErase domain) = (openedErase nextDomain).thenMap openedNative)
    (bodyRechecked : recheck openedNative change.basedMap openedSquare body nextBodySource = some nextBody)
    (methodRechecked : RawTerm.elaborate host nextScope nextMethodSource = some (Value.weaken nativeChange method.lexical))
    (nextNative : BasedRead host nextScope (binder nextDomain) nextBodySource nextMethodSource) :
    Checked nextDomain nextBody (method.weaken nativeChange parameter square methodRechecked) :=
  Checked.changeMotive change (promoted_recheck openedNative change.basedMap openedSquare body nextBody bodyRechecked)
    (method.weaken_universal nativeChange parameter square methodRechecked) selected nextNative rfl

section Sources

open SignatureKaposiKovacsDisplayedCodeJNativeSpecialization (codePointedMap)
open SignatureKaposiKovacsDisplayedCodeJPathSpecialization (pointedMap erasure_square)

variable (nativeChange : Map nextScope.total scope.total) (shown : Map Q P)
  (square : shown.thenMap over = nextOver.thenMap nativeChange)
  (startCode : recheck nativeChange shown square domain nextDomainSource = some nextDomain)

private abbrev names := (recheck_name nativeChange shown square domain nextDomainSource startCode).symm
private abbrev promoted := promoted_recheck nativeChange shown square domain nextDomain startCode
private abbrev nativeOpeningChange := (codePointedMap nativeChange domain.code.name nextDomain.code.name
  (names nativeChange shown square startCode)).basedMap
private abbrev shownOpeningChange := pointedMap domain nextDomain shown (promoted nativeChange shown square startCode)

def Checked.weakenSources (selected : Checked domain body method)
    (readBody : recheck (nativeOpeningChange nativeChange shown square startCode)
      (shownOpeningChange nativeChange shown square startCode).basedMap
      (erasure_square domain nextDomain shown (promoted nativeChange shown square startCode)
        nativeChange (names nativeChange shown square startCode) square) body nextBodySource = some nextBody)
    (readMethod : RawTerm.elaborate host nextScope nextMethodSource = some (Value.weaken nativeChange method.lexical))
    (native : BasedRead host nextScope (binder nextDomain) nextBodySource nextMethodSource) :
    Checked nextDomain nextBody (method.weaken nativeChange shown square readMethod) :=
  Checked.recheckMotive (shownOpeningChange nativeChange shown square startCode) selected nativeChange square
    (nativeOpeningChange nativeChange shown square startCode)
    (erasure_square domain nextDomain shown (promoted nativeChange shown square startCode)
      nativeChange (names nativeChange shown square startCode) square) readBody readMethod native

end Sources

end SignatureKaposiKovacsDisplayedGeneralCodeMotive

end
end NatCubical.Glue.Sections
