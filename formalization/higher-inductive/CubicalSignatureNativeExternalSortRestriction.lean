import CubicalSignatureNativeExternalSortFreeTapes
import CubicalSignatureNativeSmallAttachmentRoofRealizationComparison

namespace NatCubical.Glue.Sections.SignatureNativeExternalSortRestriction

open SignatureIdentityCompiler (Context)
open SignatureKaposiKovacsSyntax (Host Scope RawType RawSignature SignatureDerives)
open SignatureKaposiKovacsDisplayedProductRecursion (Recipe)
open SignatureKaposiKovacsExternalKernelReplay (Kernel)
open SignatureKaposiKovacsRecursiveTermReplay (ApplicationReads)
open SignatureLexicalTypeClosure (TypeForm)
open SignatureMemberConversionReplay (ConversionReplay)
open SignatureNativeMixedPrefixes (Prefix)
open SignatureNativeMixedTelescope (Telescope)
open SignatureNativeMixedRecipeCompiler (Leaf)
open SignatureNativePrefixLexicalSites (Site)
open SignatureNativePrefixRestrictions (ofTelescope)
open SignatureNativeRawTapeCompiler (Head Tape compile)
open SignatureNativeRawMemberSlotIdentityCompiler (State)
open SignatureNativeAutomaticPointQueries (native)
open SignatureNativeIntrinsicTapeCoverage (StateReady compile_complete)
open SignatureNativeFreeFragmentCompilation (UniverseTerminal)
open SignatureNativeExternalSortFreeTapes (ExternalSort certify)
open SignatureNativeRawRoofInitiality (sortStep)
open SignatureStrictAdjunctionRoofNerves (leftRoofs rightRoofs roofUnitHomotopy roofCounitHomotopy)
open SignatureNativeSmallAttachmentRoofRealizationComparison (NerveEquivalence)
open PrincipalMatching (SortCategory)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels
open CertifiedRoofEndpointChange (StrictAdjunction)
open OperationalHypercovers (Pullback)
open RoofLocalization (Functor)
open RoofNerves

universe u

noncomputable section

variable {B : Context.{u}} {P Q : Prefix B} {host : Host.{u}} {scope final : Scope.{u}}
variable {site : Site P.paths scope} {finish : Site Q.paths final}

private def SortsOnly : {P Q : Prefix B} → Telescope P Q → Prop
  | _, _, .endAt _ => True
  | _, _, .sort _ _ tail => SortsOnly tail
  | _, _, _ => False

private theorem leaf_prepend_sort {written : RawType} {formed : TypeForm scope.total}
    {recipe : Recipe host scope written formed} (leaf : Leaf host P recipe site) (terminal : written = .typeUniverse)
    (tail : Telescope leaf.next Q) (rest : SortsOnly tail) : SortsOnly (leaf.prepend tail) := by
  subst written
  cases leaf
  exact rest

private theorem head_prepend_sort {written : RawType} (head : Head host site written) (ended : UniverseTerminal written)
    (tail : Telescope head.next Q) (rest : SortsOnly tail) : SortsOnly (head.prepend tail) := by
  cases head with
  | «universe» => exact rest
  | lowered checked =>
    have terminal : checked.result.terminal = .typeUniverse := by
      rw [← checked.result.terminal_syntax, checked.result.opened_all]
      exact ended
    exact leaf_prepend_sort checked.result.leaf terminal tail rest
  | represented _ => cases ended
  | resolvedEndpoint _ => cases ended
  | codeLine _ => cases ended
  | namedCodeLine _ => cases ended
  | resolvedCodeLine _ _ => cases ended

private theorem tape_sorts {written : RawSignature} (tape : Tape host site written finish)
    (sorts : ∀ declaration ∈ written, ExternalSort declaration) : SortsOnly tape.models := by
  induction tape with
  | nil _ => trivial
  | cons head tail recurse =>
    exact head_prepend_sort head (sorts _ List.mem_cons_self).terminal tail.models
      (recurse (fun decl found => sorts decl (List.mem_cons_of_mem _ found)))

/-- The freely adjoined empty displays give a left adjoint to the literal
restriction along this installed telescope. Both functors keep the original
marked class. -/
structure FreeRestriction (telescope : Telescope P Q) where
  extend : Functor P.models Q.models
  adjunction : StrictAdjunction extend (ofTelescope telescope).functor
  extendMarked : ∀ {X Y : P.models.Obj} {f : P.models.Hom X Y}, P.Marked f → Q.Marked (extend.map f)
  restrictMarked : ∀ {X Y : Q.models.Obj} {f : Q.models.Hom X Y}, Q.Marked f → P.Marked ((ofTelescope telescope).functor.map f)

omit scope final site finish in
private def telescopeFree (telescope : Telescope P Q) (sorts : SortsOnly telescope) : FreeRestriction telescope := by
  clear site finish scope final host
  induction telescope with
  | endAt P =>
    exact ⟨Nerve.identity P.models,
      ⟨id, id, fun _ => rfl, fun _ => rfl, fun _ _ => rfl, fun _ _ => rfl⟩,
      fun mark => mark, fun mark => mark⟩
  | sort arity _ tail recurse =>
    let first := sortStep arity
    let rest := recurse sorts
    exact ⟨first.free.comp rest.extend, first.adjunction.compose rest.adjunction,
      fun mark => rest.extendMarked (first.marked _ mark), fun mark => first.forgetMarked _ (rest.restrictMarked mark)⟩
  | guarded _ _ _ => exact sorts.elim
  | endpointGuard _ _ _ _ _ _ _ => exact sorts.elim
  | codeLine _ _ _ _ => exact sorts.elim
  | repairedCodeLine _ _ _ _ _ _ => exact sorts.elim
  | namedCodeLine _ _ _ _ _ _ _ => exact sorts.elim

/-- A checked universe-terminal tape has the adjunction against its actual
earlier-model projection, with no choice of geometric step supplied. -/
def tapeFree {written : RawSignature} (tape : Tape host site written finish)
    (sorts : ∀ declaration ∈ written, ExternalSort declaration) : FreeRestriction tape.models :=
  telescopeFree tape.models (tape_sorts tape sorts)

namespace FreeRestriction

variable {telescope : Telescope P Q} (free : FreeRestriction telescope)

/-- Apply the free extension to both legs of an actual earlier roof and
transpose its strict right leg by the exact hom adjunction. -/
abbrev roofMap (X : P.models.Obj) (Y : Q.models.Obj) :=
  leftRoofs free.adjunction P.Marked Q.Marked (fun h => free.extendMarked h) X Y

/-- For any old source and any extended target, the free hom comparison
is an equivalence of the actual roof nerves, with explicit all-degree
simplicial unit and counit homotopies. -/
def roofEquivalence (X : P.models.Obj) (Y : Q.models.Obj) : NerveEquivalence (free.roofMap X Y) :=
  ⟨rightRoofs free.adjunction P.Marked Q.Marked (fun h => free.extendMarked h) (fun h => free.restrictMarked h)
      P.hypercovers X Y,
    .reverse (.step (roofUnitHomotopy free.adjunction P.Marked Q.Marked
      (fun h => free.extendMarked h) (fun h => free.restrictMarked h) P.hypercovers X Y)),
    .step (roofCounitHomotopy free.adjunction P.Marked Q.Marked
      (fun h => free.extendMarked h) (fun h => free.restrictMarked h) P.hypercovers X Y)⟩

private theorem lowerSquare {X Y Z : Q.models.Obj} {f : Q.models.Hom X Z} {g : Q.models.Hom Y Z}
    {A : P.models.Obj} {a : P.models.Hom A ((ofTelescope telescope).functor.obj X)}
    {b : P.models.Hom A ((ofTelescope telescope).functor.obj Y)}
    (agree : P.models.thenDo a ((ofTelescope telescope).functor.map f) = P.models.thenDo b ((ofTelescope telescope).functor.map g)) :
    Q.models.thenDo (free.adjunction.lower a) f = Q.models.thenDo (free.adjunction.lower b) g :=
  (free.adjunction.post a f).symm.trans ((congrArg free.adjunction.lower agree).trans (free.adjunction.post b g))

/-- The actual prefix restriction preserves strict pullbacks. Its lift is
the transpose of the original pullback lift, with no new displayed data. -/
def preservePullback {X Y Z : Q.models.Obj} {f : Q.models.Hom X Z} {g : Q.models.Hom Y Z}
    (square : Pullback f g) : Pullback ((ofTelescope telescope).functor.map f) ((ofTelescope telescope).functor.map g) where
  apex := (ofTelescope telescope).functor.obj square.apex
  left := (ofTelescope telescope).functor.map square.left
  right := (ofTelescope telescope).functor.map square.right
  square := ((ofTelescope telescope).functor.map_comp _ _).symm.trans
    ((congrArg (ofTelescope telescope).functor.map square.square).trans ((ofTelescope telescope).functor.map_comp _ _))
  lift a b agree := free.adjunction.raise (square.lift (free.adjunction.lower a) (free.adjunction.lower b) (free.lowerSquare agree))
  lift_left _a _b _agree := free.adjunction.lower_injective
    ((free.adjunction.post _ _).trans ((congrArg (Q.models.thenDo · square.left) (free.adjunction.lower_raise _)).trans
      (square.lift_left _ _ _)))
  lift_right _a _b _agree := free.adjunction.lower_injective
    ((free.adjunction.post _ _).trans ((congrArg (Q.models.thenDo · square.right) (free.adjunction.lower_raise _)).trans
      (square.lift_right _ _ _)))
  unique a b agree map left right := free.adjunction.lower_injective
    ((square.unique (free.adjunction.lower a) (free.adjunction.lower b) (free.lowerSquare agree) (free.adjunction.lower map)
      ((free.adjunction.post _ _).symm.trans (congrArg free.adjunction.lower left))
      ((free.adjunction.post _ _).symm.trans (congrArg free.adjunction.lower right))).trans (free.adjunction.lower_raise _).symm)

end FreeRestriction

variable {Allowed : ∀ {next old : Context.{u}}, Map next old → Prop}
variable (converts : ConversionReplay host.identity host.identity) (external : Kernel host host Allowed)
variable (applications : ApplicationReads host host Allowed) (identity : ∀ base : Context.{u}, Allowed (Map.identityMap base))

local notation "Driver" => native (B := B) converts external applications identity

/-- The actual native compiler produces the checked external-sort tape,
with its right adjoint restriction and free extension between the exact
returned marked model categories. -/
theorem compile_freeRestriction (state : State host site) (ready : StateReady state) {written : RawSignature}
    (checked : SignatureDerives host scope written final) (sorts : ∀ declaration ∈ written, ExternalSort declaration) :
    ∃ result, compile Driver site state written = some result ∧ result.finalScope = final ∧ Nonempty (FreeRestriction result.tape.models) := by
  obtain ⟨result, accepted, reads⟩ := compile_complete converts external applications identity state ready checked
    (certify converts external applications identity state checked sorts)
  exact ⟨result, accepted, reads, ⟨tapeFree result.tape sorts⟩⟩

end
end NatCubical.Glue.Sections.SignatureNativeExternalSortRestriction
