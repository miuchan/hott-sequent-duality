import CubicalSignatureNativeCheckedTorusFifthCoherentTransport
import CubicalSignatureNativeCheckedTorusSynchronization

namespace NatCubical.Glue.Sections.SignatureNativeCheckedTorusJComposition

open SignatureIdentityCompiler (Context)
open SignatureKaposiKovacsSyntax (Host Scope)
open SignatureNativeTorusCompositeSource (PrefixRead Reflexive)
open SignatureNativeTorusActualMotive (checked_composition)
open SignatureNativeCheckedTorusFifthLocal (localScope prefixAt)
open SignatureNativeCheckedTorusFifthCoherentTransport (Boundary Move Synchronous family_exact localArrow original_reads
  nativeBoundary nativeMove)
open SignatureNativePrefixCodeLineEndpointPaths (readSame)
open SignatureNativeTorusJComposition (Arrow request compare successive)
open SignatureNativeTorusJTransport (OriginalReads)
open SignatureNativeRelativeSectionCubes (pathMap)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels.BrownMappingPaths (applyPaths)
open BoundSides (CubeSub)

universe u

noncomputable section

/-- Compose the exact arity, displayed map, and geometric operand reads. -/
def composeMove {A B C : Context.{u}} {first : Boundary A} {middle : Boundary B} {last : Boundary C}
    (f : Move first middle) (g : Move middle last) : Move first last where
  base := f.base.thenMap g.base
  value := f.value.thenFamily g.value
  point := (congrArg (fun line => line.thenMap g.value.value) f.point).trans (congrArg f.base.thenMap g.point)
  loops side := (congrArg (fun line => line.thenMap (applyPaths g.value.value)) (f.loops side)).trans
    (congrArg f.base.thenMap (g.loops side))

private theorem move_ext {A B : Context.{u}} {first : Boundary A} {last : Boundary B}
    {f g : Move first last} (base : f.base = g.base) (value : f.value.value = g.value.value) : f = g := by
  cases f
  cases g
  cases base
  have same := FamilyMap.equal_of_value_eq (fun probe => congrArg (fun map => map.apply probe) value)
  cases same
  rfl

private theorem original_arrow_ext {S : Context.{u}} {first last : SignatureNativeTorusJComposition.Site S}
    {f g : Arrow first last} (base : f.base = g.base) (value : f.value.value = g.value.value) : f = g := by
  cases f
  cases g
  cases base
  have same := FamilyMap.equal_of_value_eq (fun probe => congrArg (fun map => map.apply probe) value)
  cases same
  rfl

variable {host : Host.{u}} {scope : Scope.{u}} (reader : PrefixRead host scope) (converts : Reflexive host)

/-- The actual local J calls at a chosen exterior evaluation. -/
def evaluatedSite {S A : Context.{u}} (chart : Map A scope.total) (exterior : Map S A) :
    SignatureNativeTorusJComposition.Site S where
  host := host
  scope := localScope chart
  reader := (prefixAt chart reader).after
  parameter := exterior
  converts := converts
  checked side := Classical.choice (checked_composition _ side converts)

section ArrowAt

variable {S A B : Context.{u}} {first : Boundary A} {last : Boundary B}
  (f : Move first last) (exterior : Map S A) (sourceChart : Map A scope.total) (targetChart : Map B scope.total)
  (sourceFamily : (Russell.decodeFibrant reader.domain.name).reindex sourceChart = first.family)
  (targetFamily : (Russell.decodeFibrant reader.domain.name).reindex targetChart = last.family)
  (source : Synchronous first reader sourceChart sourceFamily) (target : Synchronous last reader targetChart targetFamily)

/-- Read the actual original point and both whole loop operands over
    a common exterior arity, changing the target by the given move. -/
def arrowAt : Arrow (evaluatedSite reader converts sourceChart exterior)
    (evaluatedSite reader converts targetChart (exterior.thenMap f.base)) where
  base := f.base
  value := localArrow f reader sourceChart targetChart sourceFamily targetFamily
  reads :=
    let reads := original_reads f reader sourceChart targetChart sourceFamily targetFamily source target
    ⟨rfl, congrArg exterior.thenMap reads.point, fun side => congrArg exterior.thenMap (reads.loops side)⟩

theorem arrowAt_identity :
    arrowAt reader converts f (Map.identityMap A) sourceChart targetChart sourceFamily targetFamily source target =
      SignatureNativeCheckedTorusFifthCoherentTransport.checkedArrow f reader sourceChart targetChart sourceFamily targetFamily
        source target converts := rfl

end ArrowAt

private theorem retag_value_comp {A B C : Context.{u}}
    {U U' : Fibrant.{u+1,u} A} {V V' : Fibrant.{u+1,u} B} {W W' : Fibrant.{u+1,u} C}
    (source : U = U') (middle : V = V') (target : W = W')
    (f : Map U'.family.total V'.family.total) (g : Map V'.family.total W'.family.total) :
    ((readSame source.symm).thenMap (f.thenMap g)).thenMap (readSame target) =
      (((readSame source.symm).thenMap f).thenMap (readSame middle)).thenMap
        (((readSame middle.symm).thenMap g).thenMap (readSame target)) := by
  cases source
  cases middle
  cases target
  rfl

section Diagram

variable {S A B C : Context.{u}} {first : Boundary A} {middle : Boundary B} {last : Boundary C}
  (f : Move first middle) (g : Move middle last) (exterior : Map S A)
  (chart₀ : Map A scope.total) (chart₁ : Map B scope.total) (chart₂ : Map C scope.total)
  (family₀ : (Russell.decodeFibrant reader.domain.name).reindex chart₀ = first.family)
  (family₁ : (Russell.decodeFibrant reader.domain.name).reindex chart₁ = middle.family)
  (family₂ : (Russell.decodeFibrant reader.domain.name).reindex chart₂ = last.family)
  (sync₀ : Synchronous first reader chart₀ family₀) (sync₁ : Synchronous middle reader chart₁ family₁)
  (sync₂ : Synchronous last reader chart₂ family₂)

abbrev firstArrow := arrowAt reader converts f exterior chart₀ chart₁ family₀ family₁ sync₀ sync₁

abbrev nextArrow := arrowAt reader converts g (exterior.thenMap f.base) chart₁ chart₂ family₁ family₂ sync₁ sync₂

private abbrev terminal := evaluatedSite reader converts chart₂ ((exterior.thenMap f.base).thenMap g.base)

private theorem localArrow_comp_value :
    (localArrow (composeMove f g) reader chart₀ chart₂ family₀ family₂).value =
      (localArrow f reader chart₀ chart₁ family₀ family₁).value.thenMap
        (localArrow g reader chart₁ chart₂ family₁ family₂).value :=
  retag_value_comp (family_exact first reader chart₀ family₀) (family_exact middle reader chart₁ family₁)
    (family_exact last reader chart₂ family₂) f.value.value g.value.value

variable (composite : Move first last) (compares : composite = composeMove f g)

/-- Align only the exterior parameter of the direct composite. The
    original lexical base map and displayed map are retained literally. -/
def directArrow : Arrow (evaluatedSite reader converts chart₀ exterior) (terminal reader converts f g exterior chart₂) where
  base := composite.base
  value := localArrow composite reader chart₀ chart₂ family₀ family₂
  reads :=
    let direct := arrowAt reader converts composite exterior chart₀ chart₂ family₀ family₂ sync₀ sync₂
    let parameter := congrArg (fun move : Move first last => exterior.thenMap move.base) compares
    Eq.mp (congrArg (fun param => OriginalReads (prefixAt chart₀ reader).after (prefixAt chart₂ reader).after
      exterior param direct.value) parameter) direct.reads

theorem directArrow_comp :
    directArrow reader converts f g exterior chart₀ chart₂ family₀ family₂ sync₀ sync₂ composite compares =
      (firstArrow reader converts f exterior chart₀ chart₁ family₀ family₁ sync₀ sync₁).thenDo
        (nextArrow reader converts f g exterior chart₁ chart₂ family₁ family₂ sync₁ sync₂) :=
  original_arrow_ext (congrArg Move.base compares)
    ((congrArg (fun move => (localArrow move reader chart₀ chart₂ family₀ family₂).value) compares).trans
      (localArrow_comp_value reader f g chart₀ chart₁ chart₂ family₀ family₁ family₂))

/-- The strict geometric composite reads as the composite of its two
    original checked arrows over the same exterior. -/
theorem arrowAt_comp :
    arrowAt reader converts (composeMove f g) exterior chart₀ chart₂ family₀ family₂ sync₀ sync₂ =
      (firstArrow reader converts f exterior chart₀ chart₁ family₀ family₁ sync₀ sync₁).thenDo
        (nextArrow reader converts f g exterior chart₁ chart₂ family₁ family₂ sync₁ sync₂) :=
  directArrow_comp reader converts f g exterior chart₀ chart₁ chart₂ family₀ family₁ family₂ sync₀ sync₁ sync₂
    (composeMove f g) rfl

section Triple

variable {D : Context.{u}} {finish : Boundary D} (h : Move last finish) (chart₃ : Map D scope.total)
  (family₃ : (Russell.decodeFibrant reader.domain.name).reindex chart₃ = finish.family)
  (sync₃ : Synchronous finish reader chart₃ family₃) (triple : Move first finish)
  (composes : triple = composeMove (composeMove f g) h)

/-- Align the direct exterior parameter of a threefold composite and
    retain its entire original checked J arrow. -/
theorem directArrow_comp_three :
    directArrow reader converts (composeMove f g) h exterior chart₀ chart₃ family₀ family₃ sync₀ sync₃ triple composes =
      ((firstArrow reader converts f exterior chart₀ chart₁ family₀ family₁ sync₀ sync₁).thenDo
        (nextArrow reader converts f g exterior chart₁ chart₂ family₁ family₂ sync₁ sync₂)).thenDo
        (arrowAt reader converts h ((exterior.thenMap f.base).thenMap g.base) chart₂ chart₃ family₂ family₃ sync₂ sync₃) :=
  (directArrow_comp reader converts (composeMove f g) h exterior chart₀ chart₂ chart₃ family₀ family₂ family₃ sync₀ sync₂ sync₃
    triple composes).trans
      (congrArg (fun arrow => arrow.thenDo
        (arrowAt reader converts h ((exterior.thenMap f.base).thenMap g.base) chart₂ chart₃ family₂ family₃ sync₂ sync₃))
        (arrowAt_comp reader converts f g exterior chart₀ chart₁ chart₂ family₀ family₁ family₂ sync₀ sync₁ sync₂))

end Triple

/-- Compare direct and successive transport of the selected whole
    original J horn, over an arbitrary exterior arity. -/
abbrev coherence (order : Bool) := SignatureNativeTorusJComposition.composition
  (firstArrow reader converts f exterior chart₀ chart₁ family₀ family₁ sync₀ sync₁)
  (nextArrow reader converts f g exterior chart₁ chart₂ family₁ family₂ sync₁ sync₂) order

theorem coherence_end (order side : Bool) :
    ((coherence reader converts f g exterior chart₀ chart₁ chart₂ family₀ family₁ family₂ sync₀ sync₁ sync₂ order).atEnd side).value =
      if side then pathMap (request (terminal reader converts f g exterior chart₂) order)
        (successive (firstArrow reader converts f exterior chart₀ chart₁ family₀ family₁ sync₀ sync₁)
          (nextArrow reader converts f g exterior chart₁ chart₂ family₁ family₂ sync₁ sync₂) order)
      else pathMap (request (terminal reader converts f g exterior chart₂) order)
        (compare (directArrow reader converts f g exterior chart₀ chart₂ family₀ family₂ sync₀ sync₂ composite compares) order) := by
  rw [directArrow_comp reader converts f g exterior chart₀ chart₁ chart₂ family₀ family₁ family₂ sync₀ sync₁ sync₂ composite compares]
  exact SignatureNativeTorusJComposition.composition_end
    (firstArrow reader converts f exterior chart₀ chart₁ family₀ family₁ sync₀ sync₁)
    (nextArrow reader converts f g exterior chart₁ chart₂ family₁ family₂ sync₁ sync₂) order side

/-- Restrict the higher comparison on every exterior cube while
    retaining its fixed horn and both signed comparison faces. -/
abbrev coherence_restrict (order : Bool) {d e : Nat} (probe : S.At d) (sub : CubeSub d e) :=
  (coherence reader converts f g exterior chart₀ chart₁ chart₂ family₀ family₁ family₂ sync₀ sync₁ sync₂ order).natural probe sub

end Diagram

section Native

attribute [local irreducible] SignatureNativeCheckedTorusFifthModels.checkedReader

open SignatureNativeMixedPrefixes (Prefix)
open SignatureNativePrefixLexicalSites (Site)
open SignatureNativeCheckedTorusPrefix (installed)
open SignatureNativeCheckedTorusFifthModels (checkedReader actualChart chosen_family)
open SignatureNativeCheckedTorusLoops (display familyArrow)
open SignatureNativeCheckedTorusSynchronization (native_sync)

variable {K : Context.{u}} {P : Prefix K} {initial : Scope.{u}} (site : Site P.paths initial)
  (host : Host.{u}) (accepts : Reflexive host)

private abbrev NativeModel := (installed site host accepts).models.Obj

/-- The evaluated arity used by the original native checked model. -/
abbrev nativeArity (X : NativeModel site host accepts) := site.input.space (display site host accepts X).old

variable {X Y Z : NativeModel site host accepts}
  (first : (installed site host accepts).models.Hom X Y)
  (next : (installed site host accepts).models.Hom Y Z)

private abbrev nativeComposite := (installed site host accepts).models.thenDo first next

/-- The actual composite of the four-model arrows induces the
    composite of their evaluated arity and full displayed family maps. -/
theorem native_move_comp : nativeMove site host accepts (nativeComposite site host accepts first next) =
    composeMove (nativeMove site host accepts first) (nativeMove site host accepts next) :=
  move_ext (site.input.change_comp (familyArrow site host accepts first).old (familyArrow site host accepts next).old) rfl

variable {S : Context.{u}} (exterior : Map S (nativeArity site host accepts X))

private abbrev readerAt := checkedReader site host accepts
private abbrev reachedScope := SignatureNativePrefixGuardedEndpointSource.finish
  (SignatureNativeCheckedTorusPrefix.loopCode site host accepts)

private structure Evaluation {A : Context.{u}} (boundary : Boundary A)
    {host : Host.{u}} {scope : Scope.{u}} (reader : PrefixRead host scope) where
  chart : Map A scope.total
  family : (Russell.decodeFibrant reader.domain.name).reindex chart = boundary.family
  sync : Synchronous boundary reader chart family

private def evaluationOfSync {A : Context.{u}} {boundary : Boundary A}
    {host : Host.{u}} {scope : Scope.{u}} {reader : PrefixRead host scope} {chart : Map A scope.total}
    {family : (Russell.decodeFibrant reader.domain.name).reindex chart = boundary.family}
    (sync : Synchronous boundary reader chart family) : Evaluation boundary reader := ⟨chart, family, sync⟩

set_option backward.isDefEq.respectTransparency false in
private abbrev evaluation (X : NativeModel site host accepts) :
    Evaluation (nativeBoundary site host accepts X) (readerAt site host accepts) :=
  @evaluationOfSync (nativeArity site host accepts X) (nativeBoundary site host accepts X)
    host (reachedScope site host accepts) (readerAt site host accepts) (actualChart site host accepts X) (chosen_family site host accepts X)
    (native_sync site host accepts X)

private abbrev chart (X : NativeModel site host accepts) := (evaluation site host accepts X).chart
private abbrev family (X : NativeModel site host accepts) := (evaluation site host accepts X).family
private abbrev sync (X : NativeModel site host accepts) := (evaluation site host accepts X).sync

/-- The original checked J arrow over an arbitrary exterior at the
    source of an actual strict four-declaration model map. -/
abbrev nativeArrowAt := @arrowAt host (reachedScope site host accepts) (readerAt site host accepts) accepts S
  (nativeArity site host accepts X) (nativeArity site host accepts Y)
  (nativeBoundary site host accepts X) (nativeBoundary site host accepts Y)
  (nativeMove site host accepts first) exterior
  (chart site host accepts X) (chart site host accepts Y) (family site host accepts X) (family site host accepts Y)
  (sync site host accepts X) (sync site host accepts Y)

/-- The original J transport along the actual composite, with its
    target compared at the composed exterior parameter. -/
abbrev nativeDirect := @directArrow host (reachedScope site host accepts) (readerAt site host accepts) accepts S
  (nativeArity site host accepts X) (nativeArity site host accepts Y) (nativeArity site host accepts Z)
  (nativeBoundary site host accepts X) (nativeBoundary site host accepts Y) (nativeBoundary site host accepts Z)
  (nativeMove site host accepts first) (nativeMove site host accepts next) exterior
  (chart site host accepts X) (chart site host accepts Z) (family site host accepts X) (family site host accepts Z)
  (sync site host accepts X) (sync site host accepts Z)
  (nativeMove site host accepts (nativeComposite site host accepts first next)) (native_move_comp site host accepts first next)

/-- Exact equality of the whole original J arrow records, including
    the base, displayed family map, and operand preservation. -/
abbrev nativeDirect_comp := @directArrow_comp host (reachedScope site host accepts) (readerAt site host accepts) accepts S
  (nativeArity site host accepts X) (nativeArity site host accepts Y) (nativeArity site host accepts Z)
  (nativeBoundary site host accepts X) (nativeBoundary site host accepts Y) (nativeBoundary site host accepts Z)
  (nativeMove site host accepts first) (nativeMove site host accepts next) exterior
  (chart site host accepts X) (chart site host accepts Y) (chart site host accepts Z)
  (family site host accepts X) (family site host accepts Y) (family site host accepts Z)
  (sync site host accepts X) (sync site host accepts Y) (sync site host accepts Z)
  (nativeMove site host accepts (nativeComposite site host accepts first next)) (native_move_comp site host accepts first next)

/-- The native higher homotopy over both selected J orders fixes the
    whole original horn and both of its endpoint fillers. -/
abbrev nativeCoherence (order : Bool) := @coherence host (reachedScope site host accepts) (readerAt site host accepts) accepts S
  (nativeArity site host accepts X) (nativeArity site host accepts Y) (nativeArity site host accepts Z)
  (nativeBoundary site host accepts X) (nativeBoundary site host accepts Y) (nativeBoundary site host accepts Z)
  (nativeMove site host accepts first) (nativeMove site host accepts next) exterior
  (chart site host accepts X) (chart site host accepts Y) (chart site host accepts Z)
  (family site host accepts X) (family site host accepts Y) (family site host accepts Z)
  (sync site host accepts X) (sync site host accepts Y) (sync site host accepts Z) order

abbrev nativeCoherence_end (order side : Bool) := @coherence_end host (reachedScope site host accepts) (readerAt site host accepts) accepts S
  (nativeArity site host accepts X) (nativeArity site host accepts Y) (nativeArity site host accepts Z)
  (nativeBoundary site host accepts X) (nativeBoundary site host accepts Y) (nativeBoundary site host accepts Z)
  (nativeMove site host accepts first) (nativeMove site host accepts next) exterior
  (chart site host accepts X) (chart site host accepts Y) (chart site host accepts Z)
  (family site host accepts X) (family site host accepts Y) (family site host accepts Z)
  (sync site host accepts X) (sync site host accepts Y) (sync site host accepts Z)
  (nativeMove site host accepts (nativeComposite site host accepts first next)) (native_move_comp site host accepts first next) order side

abbrev nativeCoherence_restrict (order : Bool) {d e : Nat} (probe : S.At d) (sub : CubeSub d e) :=
  (nativeCoherence site host accepts first next exterior order).natural probe sub

abbrev nativeCoherence_over (order : Bool) {d : Nat} (probe : S.At d) :=
  (nativeCoherence site host accepts first next exterior order).lineAt probe

abbrev nativeDirect_checked_end (order side : Bool) {d : Nat} (probe : S.At d) :=
  SignatureNativeTorusJComposition.checked_end (nativeDirect site host accepts first next exterior) order side probe

section Triple

variable {W : NativeModel site host accepts} (last : (installed site host accepts).models.Hom Z W)

private abbrev nativeTriple := (installed site host accepts).models.thenDo (nativeComposite site host accepts first next) last

theorem native_move_comp_three : nativeMove site host accepts (nativeTriple site host accepts first next last) =
    composeMove (composeMove (nativeMove site host accepts first) (nativeMove site host accepts next))
      (nativeMove site host accepts last) :=
  (native_move_comp site host accepts (nativeComposite site host accepts first next) last).trans
    (congrArg (fun move => composeMove move (nativeMove site host accepts last)) (native_move_comp site host accepts first next))

/-- The original checked J arrow of the literal threefold composite
    equals the successive whole arrow records at the aligned exterior. -/
abbrev nativeDirectTriple_comp :=
  @directArrow_comp_three host (reachedScope site host accepts) (readerAt site host accepts) accepts S
    (nativeArity site host accepts X) (nativeArity site host accepts Y) (nativeArity site host accepts Z)
    (nativeBoundary site host accepts X) (nativeBoundary site host accepts Y) (nativeBoundary site host accepts Z)
    (nativeMove site host accepts first) (nativeMove site host accepts next) exterior
    (chart site host accepts X) (chart site host accepts Y) (chart site host accepts Z)
    (family site host accepts X) (family site host accepts Y) (family site host accepts Z)
    (sync site host accepts X) (sync site host accepts Y) (sync site host accepts Z)
    (nativeArity site host accepts W) (nativeBoundary site host accepts W) (nativeMove site host accepts last)
    (chart site host accepts W) (family site host accepts W) (sync site host accepts W)
    (nativeMove site host accepts (nativeTriple site host accepts first next last))
    (native_move_comp_three site host accepts first next last)

end Triple

end Native

end
end NatCubical.Glue.Sections.SignatureNativeCheckedTorusJComposition
