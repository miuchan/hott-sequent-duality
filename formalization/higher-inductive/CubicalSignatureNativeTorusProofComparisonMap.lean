import CubicalSignatureNativeTorusProtectedRelationComposition
import CubicalSignatureNativeTorusJTriplePasting

namespace NatCubical.Glue.Sections.SignatureNativeTorusProofComparisonMap

open BoundSides (CubeSub)
open SignatureIdentityCompiler (Context)
open SignatureNativeTorusCells (BasedSquare)
open SignatureNativeTorusCheckedFillers (data ambient)
open SignatureNativeTorusJComposition (Site Arrow Filled read request compare checked_end upper composition)
open SignatureNativeTorusProtectedFillers (hornUniform)
open SignatureNativePointedEndpointFilling (relativeEndsUniform)
open SignatureNativeTorusSquareDecode (identity readLoop cubeValue_natural)
open SignatureNativeTorusJTransport (imageRelation)
open SignatureNativeTorusProtectedFreeFace (squareAt squareAt_natural)
open SignatureNativeTorusDeclaredRelationCoherence (paste paste_pull paste_same)
open SignatureNativeCheckedTorusProofNames (Square SquaresAt nameCube nameCube_base nameCube_observes cube_ext)
open SignatureNativeRelativeSectionCubes (pathMap evaluate evaluate_end join join_end)
open SignatureNativeTorusJTriplePasting (pasting tripleCoherence tripleCoherence_end)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels
open BrownMappingPaths (paths)
open BrownMappingPathFibration (relativeEnds relativeEndsMap)
open BrownDenominators (UniformFillers)

universe u

noncomputable section

variable {S : Context.{u}} {first last : Site S} (f : Arrow first last)

private abbrev fixed (order : Bool) : Map S (relativeEnds (read last)) :=
  (pathMap (request last order) (compare f order)).thenMap (relativeEndsMap (read last))

/-- All higher cubes of protected paths between the original complete
    endpoint fillers, at the same named exterior parameter. -/
abbrev ProtectedPaths (order : Bool) := (relativeEndsMap (read last)).pullback (fixed f order)

private abbrev pathParameter (order : Bool) := (relativeEndsMap (read last)).pullbackProjection (fixed f order)

/-- Both selected J orders vary over one literal exterior cube. -/
abbrev Choices := (pathParameter f false).pullback (pathParameter f true)

def parameter : Map (Choices f) S := ⟨fun point => point.val.1.val.1, fun _ _ => rfl⟩

private def pathUniform (order : Bool) : UniformFillers (over := pathParameter f order) Cofibrations.original :=
  (relativeEndsUniform (read last) (hornUniform (data last.reader).over (ambient last.reader))).pullback (fixed f order)

/-- The paired transport choices admit uniform original-face lifts
    over the exterior parameter, with the complete horn ends fixed. -/
def parameterUniform : UniformFillers (over := parameter f) Cofibrations.original :=
  ((pathUniform f false).pullback (pathParameter f true)).compose (pathUniform f true)

variable {T : Context.{u}} (base : Map T S) (tracks : Bool → Map T (paths (Filled last)))
  (holds : ∀ order, (tracks order).thenMap (relativeEndsMap (read last)) = base.thenMap (fixed f order))

private def pairAt (order : Bool) {d : Nat} (point : T.At d) : (ProtectedPaths f order).At d :=
  ⟨(base.apply point, (tracks order).apply point), congrArg (fun map => map.apply point) (holds order)⟩

/-- Bundle any two compatible cubical families of protected paths. -/
def choose : Map T (Choices f) where
  apply point := ⟨(pairAt f base tracks holds true point, pairAt f base tracks holds false point), rfl⟩
  natural point sub := Subtype.ext (Prod.ext
    (Subtype.ext (Prod.ext (base.natural point sub) ((tracks true).natural point sub)))
    (Subtype.ext (Prod.ext (base.natural point sub) ((tracks false).natural point sub))))

theorem choose_over : (choose f base tracks holds).thenMap (parameter f) = base := rfl

variable (source : SquaresAt first.reader (first.checked false).output (first.checked true).output first.parameter)

private abbrev E := (data last.reader).total
private abbrev pointAt {d : Nat} (point : S.At d) := (data last.reader).point.apply (last.parameter.apply point)
private abbrev before {d : Nat} (order : Bool) (point : S.At d) :=
  f.value.value.apply (readLoop first.reader (first.checked order).output (first.parameter.apply point))
private abbrev after {d : Nat} (order : Bool) (point : S.At d) :=
  readLoop last.reader (last.checked order).output (last.parameter.apply point)

private theorem prescribed_horn {d : Nat} (order : Bool) (path : (ProtectedPaths f order).At d)
    (point : S.At d) (same : path.val.1 = point) :
    (read last).apply path.val.2 = (request last order).apply (S.restrict point CubeSub.weaken) :=
  (congrArg (fun ends => ends.named) path.property).trans
    (((compare f order).lineAt path.val.1).trans (((request last order).natural path.val.1 CubeSub.weaken).trans
      (congrArg (fun parameter => (request last order).apply (S.restrict parameter CubeSub.weaken)) same)))

private theorem track_endpoint {d : Nat} (order side : Bool) (path : (ProtectedPaths f order).At d)
    (point : S.At d) (same : path.val.1 = point) :
    upper last ((Filled last).restrict path.val.2 (CubeSub.close side)) =
      if side then after (last := last) order point else before f order point :=
  (congrArg (fun ends => upper last (ends.point side)) path.property).trans
    ((checked_end f order side path.val.1).trans
      (congrArg (fun point => if side then after (last := last) order point else before f order point) same))

private def pathSquare {d : Nat} (order : Bool) (path : (ProtectedPaths f order).At d)
    (point : S.At d) (same : path.val.1 = point) :
    BasedSquare (data last.reader).over (last.parameter.apply point) (pointAt (last := last) point)
      (before f order point) (after (last := last) order point) :=
  let read := squareAt last order point path.val.2 (prescribed_horn f order path point same)
  ⟨read.value, read.atBase, read.lower.trans (track_endpoint f order false path point same),
    read.upper.trans (track_endpoint f order true path point same), read.side⟩

private abbrev image {d : Nat} (point : S.At d) :=
  imageRelation first.reader last.reader first.parameter last.parameter f.value f.reads first.converts first.checked source point

private def transported {d : Nat} (choice : (Choices f).At d) :
    Square last.reader (last.checked false).output (last.checked true).output
      (last.parameter.apply ((parameter f).apply choice)) :=
  let point := (parameter f).apply choice
  paste (ambient last.reader) (pathSquare f false choice.val.2 point choice.property)
    (image f source point) (pathSquare f true choice.val.1 point rfl)

private theorem transported_natural {d e : Nat} (choice : (Choices f).At d) (sub : CubeSub d e) :
    (E (last := last)).restrict (transported f source choice).value sub.lift.lift =
      (transported f source ((Choices f).restrict choice sub)).value := by
  let point := (parameter f).apply choice
  let moved := (Choices f).restrict choice sub
  let atNext := S.restrict point sub
  exact paste_pull (ambient last.reader) sub (last.parameter.natural point sub)
    (((data last.reader).point.natural (last.parameter.apply point) sub).trans
      (congrArg (data last.reader).point.apply (last.parameter.natural point sub))) _ _ _ _ _ _
    (squareAt_natural last false (point := point) (next := atNext)
      (held := prescribed_horn f false choice.val.2 point choice.property)
      (heldAfter := prescribed_horn f false moved.val.2 atNext moved.property) sub rfl)
    ((f.value.value.natural _ sub.lift.lift).trans (congrArg f.value.value.apply (source.natural point sub)))
    (squareAt_natural last true (point := point) (next := atNext)
      (held := prescribed_horn f true choice.val.1 point rfl)
      (heldAfter := prescribed_horn f true moved.val.1 atNext rfl) sub rfl)

abbrev ProofCode := (identity last.reader (last.checked false).output (last.checked true).output).code

abbrev proofProjection := (Russell.decodeFibrant (ProofCode (last := last))).family.projection

/-- Paste the two endpoint comparisons with the transported source
    square and encode the result as a cube in the checked proof family. -/
def proofMap : Map (Choices f) (Russell.decodeFibrant (ProofCode (last := last))).family.total where
  apply choice := nameCube last.reader (last.checked false).output (last.checked true).output (transported f source choice)
  natural choice sub := by
    let lower := (last.checked false).output
    let upper := (last.checked true).output
    let first := transported f source choice
    let next := transported f source ((Choices f).restrict choice sub)
    apply cube_ext last.reader lower upper
    · exact (congrArg (fun point => last.scope.total.restrict point sub) (nameCube_base last.reader lower upper first)).trans
        ((last.parameter.natural ((parameter f).apply choice) sub).trans (nameCube_base last.reader lower upper next).symm)
    · exact (cubeValue_natural last.reader lower upper (nameCube last.reader lower upper first) sub).symm.trans
        ((congrArg (fun cube => (E (last := last)).restrict cube sub.lift.lift)
          (nameCube_observes last.reader lower upper first)).trans
          ((transported_natural f source choice sub).trans (nameCube_observes last.reader lower upper next).symm))

theorem proofMap_over : (proofMap f source).thenMap (proofProjection (last := last)) = (parameter f).thenMap last.parameter :=
  Map.equal_of_apply_eq fun point =>
    nameCube_base last.reader (last.checked false).output (last.checked true).output (transported f source point)

section ChoiceIndependence

variable (left right : Map S (Choices f))
  (leftReads : left.thenMap (parameter f) = Map.identityMap S)
  (rightReads : right.thenMap (parameter f) = Map.identityMap S)

private def joinChoices : RelativeMapHomotopy (Map.identityMap S) (parameter f) :=
  join (parameterUniform f) (Map.identityMap S) left right leftReads rightReads

/-- Arbitrary choices of the protected paths give homotopic fifth
    proof maps relative to their actual target exterior parameter. -/
def compareChoices : RelativeMapHomotopy last.parameter (proofProjection (last := last)) :=
  evaluate (Map.identityMap S) (joinChoices f left right leftReads rightReads) (proofMap f source) last.parameter
    (proofMap_over f source)

theorem compareChoices_end (side : Bool) :
    ((compareChoices f source left right leftReads rightReads).atEnd side).value =
      (if side then right else left).thenMap (proofMap f source) :=
  (evaluate_end (Map.identityMap S) (joinChoices f left right leftReads rightReads) (proofMap f source) last.parameter
    (proofMap_over f source) side).trans (congrArg (fun choice => choice.thenMap (proofMap f source))
      (join_end (parameterUniform f) (Map.identityMap S) left right leftReads rightReads side))

end ChoiceIndependence

variable (higher : ∀ order, SignatureNativeTorusProtectedFreeFace.Parallel last order (compare f order))

/-- The cubical constraints are the original endpoints at the named
    source parameter, in both orders. -/
private def higherAt (order : Bool) {d : Nat} (point : S.At d) : (ProtectedPaths f order).At (d+1) :=
  ⟨(S.restrict point CubeSub.weaken, (higher order).line point),
    ((higher order).lineAt point).trans ((fixed f order).natural point CubeSub.weaken)⟩

/-- Any paired higher comparison of the chosen protected paths lifts
    over the original exterior variable. -/
def comparisonLine : RelativeMapHomotopy (Map.identityMap S) (parameter f) where
  line point := ⟨(higherAt f higher true point, higherAt f higher false point), rfl⟩
  lineAt _ := rfl
  natural point sub := Subtype.ext (Prod.ext
    (Subtype.ext (Prod.ext (restrict_weaken_lift S point sub) ((higher true).natural point sub)))
    (Subtype.ext (Prod.ext (restrict_weaken_lift S point sub) ((higher false).natural point sub))))

def comparisonProof : RelativeMapHomotopy last.parameter (proofProjection (last := last)) :=
  evaluate (Map.identityMap S) (comparisonLine f higher) (proofMap f source) last.parameter (proofMap_over f source)

variable {middle : Site S} (firstMove : Arrow first middle) (nextMove : Arrow middle last)

private theorem hom_ext {A B C : Context.{u}} {p : Map A C} {q : Map B C}
    {left right : RelativeMapHomotopy p q} (same : ∀ {d} (point : A.At d), left.line point = right.line point) : left = right := by
  have lines : @left.line = @right.line := funext fun _ => funext same
  cases left
  cases right
  cases lines
  rfl

/-- The binary comparison constructed with the two chosen horn
    homotopies is exactly the image under the cubical proof map. -/
theorem reads_binary (source : SquaresAt first.reader (first.checked false).output (first.checked true).output first.parameter) :
    comparisonProof (firstMove.thenDo nextMove) source (composition firstMove nextMove) =
      SignatureNativeTorusProtectedRelationComposition.proofHomotopy firstMove nextMove source := by
  let composite := firstMove.thenDo nextMove
  let higher := composition firstMove nextMove
  let direct := comparisonProof composite source higher
  let named := SignatureNativeTorusProtectedRelationComposition.proofHomotopy firstMove nextMove source
  apply hom_ext
  intro d point
  apply cube_ext last.reader (last.checked false).output (last.checked true).output
  · exact (direct.lineAt point).trans (named.lineAt point).symm
  · let chosen := (comparisonLine composite higher).line point
    have atBase := (last.parameter.natural point CubeSub.weaken).symm
    have atPoint := (congrArg (data last.reader).point.apply atBase).trans
      ((data last.reader).point.natural (last.parameter.apply point) CubeSub.weaken).symm
    have imageAt : (image composite source (S.restrict point CubeSub.weaken)).value =
        ((image composite source point).pull CubeSub.weaken).value :=
      ((composite.value.value.natural _ CubeSub.weaken.lift.lift).trans
        (congrArg composite.value.value.apply (source.natural point CubeSub.weaken))).symm
    have same : (transported composite source chosen).value =
        (SignatureNativeTorusProtectedRelationComposition.comparisonCube firstMove nextMove source point).value :=
      paste_same (ambient last.reader) atBase atPoint _ _ _ _ _ _ rfl imageAt rfl
    exact (nameCube_observes last.reader (last.checked false).output (last.checked true).output _).trans
      (same.trans (SignatureNativeTorusProtectedRelationComposition.proofHomotopy_reads firstMove nextMove source point).symm)

section Triple

variable {A B C D : Site S} (first : Arrow A B) (next : Arrow B C) (last : Arrow C D)
  (original : SquaresAt A.reader (A.checked false).output (A.checked true).output A.parameter)

private abbrev totalArrow := (first.thenDo next).thenDo last
private abbrev twice {d : Nat} (point : S.At d) := S.restrict (S.restrict point CubeSub.weaken) CubeSub.weaken

private theorem twice_eq {d : Nat} (point : S.At d) :
    twice point = S.restrict point (CubeSub.weaken.thenDo CubeSub.weaken.lift) :=
  (S.compose point CubeSub.weaken CubeSub.weaken).trans (congrArg (S.restrict point) (by funext _; rfl))

private theorem tripleConstraint (order : Bool) {d : Nat} (point : S.At d) :
    (relativeEndsMap (read D)).apply ((tripleCoherence first next last order).line point) =
      (fixed (totalArrow first next last) order).apply (twice point) := by
  let pair := tripleCoherence first next last order
  let prior := pasting first next last false order
  have named := congrArg (fun ends => ends.named) (pair.lineAt point)
  change (relativeEndsMap (read D)).apply (pair.line point) =
    (relativeEnds (read D)).restrict ((relativeEndsMap (read D)).apply (prior.line point)) CubeSub.weaken.lift at named
  let base := fixed (totalArrow first next last) order
  exact named.trans ((congrArg (fun cube => (relativeEnds (read D)).restrict cube CubeSub.weaken.lift) (prior.lineAt point)).trans
    (((relativeEnds (read D)).compose (base.apply point) CubeSub.weaken CubeSub.weaken.lift).trans
      ((base.natural point (CubeSub.weaken.thenDo CubeSub.weaken.lift)).trans (congrArg base.apply (twice_eq point).symm))))

private def tripleAt (order : Bool) {d : Nat} (point : S.At d) :
    (ProtectedPaths (totalArrow first next last) order).At ((d+1)+1) :=
  ⟨(twice point, (tripleCoherence first next last order).line point), tripleConstraint first next last order point⟩

private theorem tripleAt_parameter (order : Bool) {d : Nat} (point : S.At d) :
    (pathParameter (totalArrow first next last) order).apply (tripleAt first next last order point) = twice point := rfl

private def tripleChoice {d : Nat} (point : S.At d) : (Choices (totalArrow first next last)).At ((d+1)+1) :=
  ⟨(tripleAt first next last true point, tripleAt first next last false point),
    (tripleAt_parameter first next last false point).trans (tripleAt_parameter first next last true point).symm⟩

/-- The two grouped protected pastings give a higher cube in the
    full fifth proof family with both original outer times retained. -/
def tripleProofCube {d : Nat} (point : S.At d) :
    (Russell.decodeFibrant (ProofCode (last := D))).family.total.At ((d+1)+1) :=
  (proofMap (totalArrow first next last) original).apply (tripleChoice first next last point)

theorem tripleProofCube_over {d : Nat} (point : S.At d) :
    (proofProjection (last := D)).apply (tripleProofCube first next last original point) =
      D.parameter.apply (twice point) :=
  congrArg (fun map => map.apply (tripleChoice first next last point)) (proofMap_over (totalArrow first next last) original)

private theorem tripleChoice_face {d : Nat} (point : S.At d) (side : Bool) :
    (Choices (totalArrow first next last)).restrict (tripleChoice first next last point) (CubeSub.close side).lift =
      (comparisonLine (totalArrow first next last) (pasting first next last side)).line point := by
  have base : S.restrict (twice point) (CubeSub.close side).lift = S.restrict point CubeSub.weaken :=
    (restrict_weaken_lift S (S.restrict point CubeSub.weaken) (CubeSub.close side)).trans
      (congrArg (fun value => S.restrict value CubeSub.weaken) (restrict_weaken_close S point side))
  have endAt (order : Bool) : (paths (Filled D)).restrict ((tripleCoherence first next last order).line point)
      (CubeSub.close side).lift = (pasting first next last side order).line point := by
    cases side <;> exact congrArg (fun map => map.apply point) (tripleCoherence_end first next last order _)
  exact Subtype.ext (Prod.ext (Subtype.ext (Prod.ext base (endAt true))) (Subtype.ext (Prod.ext base (endAt false))))

theorem tripleProofCube_face {d : Nat} (point : S.At d) (side : Bool) :
    (Russell.decodeFibrant (ProofCode (last := D))).family.total.restrict (tripleProofCube first next last original point)
      (CubeSub.close side).lift =
      (comparisonProof (totalArrow first next last) original (pasting first next last side)).line point :=
  ((proofMap (totalArrow first next last) original).natural (tripleChoice first next last point) (CubeSub.close side).lift).trans
    (congrArg (proofMap (totalArrow first next last) original).apply (tripleChoice_face first next last point side))

theorem tripleProofCube_natural {d e : Nat} (point : S.At d) (sub : CubeSub d e) :
    (Russell.decodeFibrant (ProofCode (last := D))).family.total.restrict (tripleProofCube first next last original point)
      sub.lift.lift = tripleProofCube first next last original (S.restrict point sub) := by
  have base : S.restrict (twice point) sub.lift.lift = twice (S.restrict point sub) :=
    (restrict_weaken_lift S (S.restrict point CubeSub.weaken) sub.lift).trans
      (congrArg (fun value => S.restrict value CubeSub.weaken) (restrict_weaken_lift S point sub))
  have step (order : Bool) : (ProtectedPaths (totalArrow first next last) order).restrict
      (tripleAt first next last order point) sub.lift.lift = tripleAt first next last order (S.restrict point sub) :=
    Subtype.ext (Prod.ext base ((tripleCoherence first next last order).natural point sub))
  exact ((proofMap (totalArrow first next last) original).natural (tripleChoice first next last point) sub.lift.lift).trans
    (congrArg (proofMap (totalArrow first next last) original).apply (Subtype.ext (Prod.ext (step true) (step false))))

end Triple

section Native

open SignatureKaposiKovacsSyntax (Host Scope)
open SignatureNativeMixedPrefixes (Prefix)
open SignatureNativeCheckedTorusPrefix (installed)
open SignatureNativeTorusCompositeSource (Reflexive)
open SignatureNativeCheckedTorusFifthCoherentTransport (nativeMove)
open SignatureNativeCheckedTorusJComposition (nativeArity nativeArrowAt)

attribute [local irreducible] SignatureNativeCheckedTorusFifthModels.checkedReader

variable {K : Context.{u}} {P : Prefix K} {initial : Scope.{u}}
  (site : SignatureNativePrefixLexicalSites.Site P.paths initial) (host : Host.{u}) (accepts : Reflexive host)
  {W X Y Z : (installed site host accepts).models.Obj}
  (f : (installed site host accepts).models.Hom W X) (g : (installed site host accepts).models.Hom X Y)
  (h : (installed site host accepts).models.Hom Y Z) (exterior : Map S (nativeArity site host accepts W))

private abbrev firstNative := nativeArrowAt site host accepts f exterior
private abbrev nextExterior := exterior.thenMap (nativeMove site host accepts f).base
private abbrev nextNative := nativeArrowAt site host accepts g (nextExterior site host accepts f exterior)
private abbrev lastNative := nativeArrowAt site host accepts h
  ((nextExterior site host accepts f exterior).thenMap (nativeMove site host accepts g).base)
private abbrev sourceOf {A B : Site S} (_ : Arrow A B) := A
private abbrev NativeSource (A : Site S) := SquaresAt A.reader (A.checked false).output (A.checked true).output A.parameter

variable (original : NativeSource (sourceOf (firstNative site host accepts f exterior)))

/-- The checked proof cube for the two grouped pastings of three
    actual native model arrows over any original exterior chart. -/
abbrev nativeTripleProofCube {d : Nat} (point : S.At d) :=
  tripleProofCube (firstNative site host accepts f exterior) (nextNative site host accepts f g exterior)
    (lastNative site host accepts f g h exterior) original point

abbrev nativeTripleProofCube_face {d : Nat} (point : S.At d) (side : Bool) :=
  tripleProofCube_face (firstNative site host accepts f exterior) (nextNative site host accepts f g exterior)
    (lastNative site host accepts f g h exterior) original point side

abbrev nativeTripleProofCube_natural {d e : Nat} (point : S.At d) (sub : CubeSub d e) :=
  tripleProofCube_natural (firstNative site host accepts f exterior) (nextNative site host accepts f g exterior)
    (lastNative site host accepts f g h exterior) original point sub

end Native

end
end NatCubical.Glue.Sections.SignatureNativeTorusProofComparisonMap
