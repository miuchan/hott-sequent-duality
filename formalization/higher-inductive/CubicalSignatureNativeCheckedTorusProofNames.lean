import CubicalSignatureNativeCheckedTorusFreeModel
import CubicalSignatureNativeCheckedTorus
import CubicalSignatureNativeTorusSquareDecode
import CubicalSignatureNativePrefixCodeLineEndpointPaths

namespace NatCubical.Glue.Sections.SignatureNativeCheckedTorusProofNames

open BoundSides (CubeSub)
open SquareAxes (swapFresh swap_close swap_close_lift swap_lift_lift dropBoth dropBoth_swap)
open SignatureIdentityCompiler (Context MemberIdentity)
open SignatureSurface (Term MemberAt)
open SignatureKaposiKovacsSyntax (Host Scope RawTerm)
open SignatureNativePrefixCodeLineEndpointPaths (readSame)
open SignatureNativeTorusCompositeSource (PrefixRead Reflexive squareCode)
open SignatureNativeTorusCheckedFillers (data)
open SignatureNativeTorusActualMotive (CheckedComposition)
open SignatureNativeTorusSquareDecode (identity readLoop decode code_reads)
open SignatureNativeTorusCells (BasedSquare)

universe u

noncomputable section

section Identity

variable {K : Context.{u}} (meaning : MemberIdentity K)

private theorem retag_read {first next : Fibrant.{u+1,u} K} (same : first = next)
    {d : Nat} (cube : next.family.total.At d) :
    (show Map first.family.total next.family.total from same ▸ Map.identityMap _).apply
      ((readSame same).apply cube) = cube := by
  cases same
  rfl

private theorem read_retag {first next : Fibrant.{u+1,u} K} (same : first = next)
    {d : Nat} (cube : first.family.total.At d) :
    (readSame same).apply ((show Map first.family.total next.family.total from same ▸ Map.identityMap _).apply cube) = cube := by
  cases same
  rfl

/-- Name the actual whole member of an identity in its Russell code. -/
private def pack : Map meaning.line.displayed.total (Russell.decodeFibrant meaning.code).family.total :=
  (SmallDisplayedPaths.decodeMap meaning.ambient meaning.line).thenMap (readSame meaning.code_decodes)

private theorem pack_reads {d : Nat} (cube : meaning.line.displayed.total.At d) :
    meaning.proofDecode.apply ((pack meaning).apply cube) = cube := by
  change (SmallDisplayedPaths.encodeMap meaning.ambient meaning.line).apply
    ((show Map (Russell.decodeFibrant meaning.code).family.total meaning.family.family.total from
      meaning.code_decodes ▸ Map.identityMap _).apply
      ((readSame meaning.code_decodes).apply ((SmallDisplayedPaths.decodeMap meaning.ambient meaning.line).apply cube))) = cube
  let unfolded : meaning.family.family.total.At d := (SmallDisplayedPaths.decodeMap meaning.ambient meaning.line).apply cube
  exact (congrArg (SmallDisplayedPaths.encodeMap meaning.ambient meaning.line).apply
    (retag_read meaning.code_decodes unfolded)).trans
    (Sigma.ext rfl (heq_of_eq (SmallDisplayedPaths.Member.encode_decode cube.2)))

private theorem reads_pack {d : Nat} (cube : (Russell.decodeFibrant meaning.code).family.total.At d) :
    (pack meaning).apply (meaning.proofDecode.apply cube) = cube := by
  let retag : Map (Russell.decodeFibrant meaning.code).family.total meaning.family.family.total :=
    meaning.code_decodes ▸ Map.identityMap _
  change (readSame meaning.code_decodes).apply
    ((SmallDisplayedPaths.decodeMap meaning.ambient meaning.line).apply
      ((SmallDisplayedPaths.encodeMap meaning.ambient meaning.line).apply (retag.apply cube))) = cube
  exact (congrArg (readSame meaning.code_decodes).apply
    (Sigma.ext (β := fun point => meaning.family.family.fibre point) rfl
      (heq_of_eq (SmallDisplayedPaths.Member.decode_encode (retag.apply cube).2)))).trans
        (read_retag meaning.code_decodes cube)

private theorem proof_injective {d : Nat} : Function.Injective (@meaning.proofDecode.apply d) :=
  fun first next same => (reads_pack meaning first).symm.trans
    ((congrArg (pack meaning).apply same).trans (reads_pack meaning next))

private theorem pack_base {d : Nat} (cube : meaning.line.displayed.total.At d) :
    ((pack meaning).apply cube).1 = cube.1 :=
  (meaning.proof_decode_parameter ((pack meaning).apply cube)).symm.trans
    (congrArg Sigma.fst (pack_reads meaning cube))

end Identity

private theorem swap_twice (d : Nat) : (swapFresh d).thenDo (swapFresh d) = CubeSub.identity := by
  funext axis
  exact Fin.cases rfl (Fin.cases rfl (fun _ => rfl)) axis

variable {host : Host.{u}} {scope : Scope.{u}} (reader : PrefixRead host scope)
  (first next : MemberAt reader.loopCode)

abbrev Square {d : Nat} (parameter : scope.total.At d) :=
  BasedSquare (data reader).over parameter ((data reader).point.apply parameter)
    (readLoop reader first parameter) (readLoop reader next parameter)

private abbrev inner := reader.loopIdentity
private abbrev older {d : Nat} (parameter : scope.total.At d) := scope.total.restrict parameter CubeSub.weaken

private def innerCube {d : Nat} {parameter : scope.total.At d} (square : Square reader first next parameter) :
    (inner reader).line.displayed.total.At (d+1) :=
  ⟨older parameter, ⟨(data reader).total.restrict square.value (swapFresh d), by
    have named := ((data reader).over.natural square.value (swapFresh d)).symm.trans
      (congrArg (fun point => scope.total.restrict point (swapFresh d)) square.atBase)
    exact named.trans ((scope.total.compose parameter (dropBoth d) (swapFresh d)).trans
      ((congrArg (scope.total.restrict parameter) (dropBoth_swap d)).trans
        (scope.total.compose parameter CubeSub.weaken CubeSub.weaken).symm)),
    fun side => by
      have read := ((data reader).total.compose square.value (swapFresh d) (CubeSub.close side)).trans
        ((congrArg ((data reader).total.restrict square.value) (swap_close d side)).trans (square.side side))
      cases side <;> exact read.trans ((data reader).point.natural parameter CubeSub.weaken)⟩⟩

private theorem outer_end {d : Nat} {parameter : scope.total.At d} (square : Square reader first next parameter) (side : Bool) :
    (Russell.decodeFibrant (inner reader).code).family.total.restrict
      ((pack (inner reader)).apply (innerCube reader first next square)) (CubeSub.close side) =
      ((identity reader first next).line.endpoint side).apply parameter := by
  apply proof_injective (inner reader)
  let cube := innerCube reader first next square
  let named := (pack (inner reader)).apply cube
  let other := ((identity reader first next).line.endpoint side).apply parameter
  have pulled : (inner reader).proofDecode.apply
      ((Russell.decodeFibrant (inner reader).code).family.total.restrict named (CubeSub.close side)) =
      (inner reader).line.displayed.total.restrict cube (CubeSub.close side) :=
    ((inner reader).proofDecode.natural named (CubeSub.close side)).symm.trans
      (congrArg (fun point => (inner reader).line.displayed.total.restrict point (CubeSub.close side))
        (pack_reads (inner reader) cube))
  have base : scope.total.restrict (older parameter) (CubeSub.close side) =
      ((inner reader).proofDecode.apply other).1 := by
    have reads := (inner reader).proof_decode_parameter other
    cases side
    · exact (restrict_weaken_close scope.total parameter false).trans
        ((reads.trans (first.atParameter parameter)).symm)
    · exact (restrict_weaken_close scope.total parameter true).trans
        ((reads.trans (next.atParameter parameter)).symm)
  refine pulled.trans (Sigma.ext base (PathLine.Member.heq_value base ?_))
  change (data reader).total.restrict ((data reader).total.restrict square.value (swapFresh d))
    (CubeSub.close side).lift = ((inner reader).proofDecode.apply other).2.value
  have recovered := ((data reader).total.compose square.value (swapFresh d) (CubeSub.close side).lift).trans
    (congrArg ((data reader).total.restrict square.value) (swap_close_lift d side))
  cases side
  · exact recovered.trans square.lower
  · exact recovered.trans square.upper

private def outerCube {d : Nat} {parameter : scope.total.At d} (square : Square reader first next parameter) :
    (identity reader first next).line.displayed.total.At d :=
  ⟨parameter, ⟨(pack (inner reader)).apply (innerCube reader first next square),
    pack_base (inner reader) _, outer_end reader first next square⟩⟩

/-- A whole globular square at each actual exterior parameter, natural
    under all original cubical substitutions. -/
structure Squares where
  square : ∀ {d} (parameter : scope.total.At d), Square reader first next parameter
  natural : ∀ {d e} (parameter : scope.total.At d) (sub : CubeSub d e),
    (data reader).total.restrict (square parameter).value sub.lift.lift = (square (scope.total.restrict parameter sub)).value

variable (sections : Squares reader first next)

private theorem inner_change {d e : Nat} {parameter : scope.total.At d} {target : scope.total.At e}
    (sub : CubeSub d e) (atBase : scope.total.restrict parameter sub = target)
    (old : Square reader first next parameter) (new : Square reader first next target)
    (atSquare : (data reader).total.restrict old.value sub.lift.lift = new.value) :
    (inner reader).line.displayed.total.restrict (innerCube reader first next old) sub.lift =
      innerCube reader first next new := by
  let base := (restrict_weaken_lift scope.total parameter sub).trans (congrArg older atBase)
  refine Sigma.ext base ?_
  apply PathLine.Member.heq_value base
  change (data reader).total.restrict ((data reader).total.restrict old.value (swapFresh d))
    sub.lift.lift = (data reader).total.restrict new.value (swapFresh e)
  rw [(data reader).total.compose, swap_lift_lift, ← (data reader).total.compose, atSquare]

/-- Read the two nested native proof fibres as one whole square in
    the ambient displayed family. -/
def observe {d : Nat} (cube : (Russell.decodeFibrant (identity reader first next).code).family.total.At d) :
    (data reader).total.At ((d+1)+1) :=
  (data reader).total.restrict ((inner reader).proofDecode.apply
    ((identity reader first next).proofDecode.apply cube).2.value).2.value (swapFresh d)

/-- A whole based square names an arbitrary proof cube, with its
    original exterior parameter. -/
def nameCube {d : Nat} {parameter : scope.total.At d} (square : Square reader first next parameter) :
    (Russell.decodeFibrant (identity reader first next).code).family.total.At d :=
  (pack (identity reader first next)).apply (outerCube reader first next square)

theorem nameCube_base {d : Nat} {parameter : scope.total.At d} (square : Square reader first next parameter) :
    (nameCube reader first next square).1 = parameter :=
  pack_base (identity reader first next) (outerCube reader first next square)

theorem nameCube_observes {d : Nat} {parameter : scope.total.At d} (square : Square reader first next parameter) :
    observe reader first next (nameCube reader first next square) = square.value := by
  have outer := congrArg (fun cube : (identity reader first next).line.displayed.total.At d => cube.2.value)
    (pack_reads (identity reader first next) (outerCube reader first next square))
  have innerRead := congrArg (fun cube : (inner reader).line.displayed.total.At (d+1) => cube.2.value)
    (pack_reads (inner reader) (innerCube reader first next square))
  unfold observe nameCube
  rw [outer]
  change (data reader).total.restrict ((inner reader).proofDecode.apply
    ((pack (inner reader)).apply (innerCube reader first next square))).2.value (swapFresh d) = square.value
  rw [innerRead]
  change (data reader).total.restrict ((data reader).total.restrict square.value (swapFresh d)) (swapFresh d) = square.value
  rw [(data reader).total.compose, swap_twice, (data reader).total.identity]

section AtSite

variable {T : Context.{u}} (site : Map T scope.total)

/-- The exterior cubes may come from any evaluated arity mapped to
    the actual earlier lexical scope. -/
structure SquaresAt where
  square : ∀ {d} (point : T.At d), Square reader first next (site.apply point)
  natural : ∀ {d e} (point : T.At d) (sub : CubeSub d e),
    (data reader).total.restrict (square point).value sub.lift.lift = (square (T.restrict point sub)).value

variable (selected : SquaresAt reader first next site)

private def expandedAt : Map T (identity reader first next).line.displayed.total where
  apply point := outerCube reader first next (selected.square point)
  natural point sub := Sigma.ext (site.natural point sub) (PathLine.Member.heq_value (site.natural point sub)
    (((pack (inner reader)).natural (innerCube reader first next (selected.square point)) sub.lift).trans
      (congrArg (pack (inner reader)).apply
        (inner_change reader first next sub (site.natural point sub) _ _ (selected.natural point sub)))))

private abbrev stored := (expandedAt reader first next site selected).thenMap (pack (identity reader first next))

private theorem stored_base {d : Nat} (point : T.At d) :
    ((stored reader first next site selected).apply point).1 = site.apply point :=
  pack_base (identity reader first next) ((expandedAt reader first next site selected).apply point)

/-- A natural interpreted square gives a native member after
    substituting the actual arity chart into the original code. -/
def nameAt : MemberAt (site.thenMap (identity reader first next).code) :=
  SignatureLexical.member site _ (stored reader first next site selected) (stored_base reader first next site selected)

/-- Read the whole native proof in the original lexical code
    along the same chart that was used to name it. -/
theorem nameAt_reads {d : Nat} (point : T.At d) :
    (SignatureLexical.decodedMap site (identity reader first next).code).value.apply
      ((nameAt reader first next site selected).term.name.apply point) =
      (stored reader first next site selected).apply point :=
  SignatureLexical.member_reads site _ _ (stored_base reader first next site selected) point


private theorem stored_square {d : Nat} (point : T.At d) :
    observe reader first next ((stored reader first next site selected).apply point) =
      (selected.square point).value :=
  nameCube_observes reader first next (selected.square point)

/-- Exact square readback after the native decoder projects along the
    evaluated arity chart. -/
theorem nameAt_whole {d : Nat} (point : T.At d) :
    observe reader first next ((SignatureLexical.decodedMap site (identity reader first next).code).value.apply
      ((nameAt reader first next site selected).term.name.apply point)) =
        (selected.square point).value :=
  (congrArg (observe reader first next) (nameAt_reads reader first next site selected point)).trans
    (stored_square reader first next site selected point)

end AtSite

private abbrev atScope : SquaresAt reader first next (Map.identityMap scope.total) :=
  ⟨sections.square, sections.natural⟩

private abbrev expanded := expandedAt reader first next (Map.identityMap scope.total)
  (atScope reader first next sections)

/-- Reconstruct an actual native proof from the full family of squares. -/
def name : MemberAt (identity reader first next).code :=
  ⟨Term.named ((expanded reader first next sections).thenMap (pack (identity reader first next))),
    fun point => pack_base (identity reader first next) ((expanded reader first next sections).apply point)⟩

theorem decode_name {d : Nat} (parameter : scope.total.At d) :
    decode reader first next (name reader first next sections) parameter = sections.square parameter :=
  BasedSquare.ext (stored_square reader first next (Map.identityMap scope.total)
    (atScope reader first next sections) parameter)

/-- Forget the spelling of the proof term while retaining its entire
    native square at each exterior parameter. -/
def read (proof : MemberAt (identity reader first next).code) : Squares reader first next where
  square := decode reader first next proof
  natural := SignatureNativeTorusSquareDecode.decode_natural reader first next proof

private theorem undoSwap {d : Nat} (value : (data reader).total.At ((d+1)+1)) :
    (data reader).total.restrict ((data reader).total.restrict value (swapFresh d)) (swapFresh d) = value := by
  rw [(data reader).total.compose, swap_twice, (data reader).total.identity]

/-- An arbitrary proof cube is determined by its base and its whole square. -/
theorem cube_ext {d : Nat} {old new : (Russell.decodeFibrant (identity reader first next).code).family.total.At d}
    (base : old.1 = new.1) (same : observe reader first next old = observe reader first next new) : old = new := by
  let outer := identity reader first next
  let a := outer.proofDecode.apply old
  let b := outer.proofDecode.apply new
  have overExterior : a.1 = b.1 :=
    (outer.proof_decode_parameter old).trans (base.trans (outer.proof_decode_parameter new).symm)
  apply proof_injective outer
  refine Sigma.ext overExterior (PathLine.Member.heq_value overExterior ?_)
  let opened := inner reader
  let c := opened.proofDecode.apply a.2.value
  let e := opened.proofDecode.apply b.2.value
  have overInterior : c.1 = e.1 :=
    (opened.proof_decode_parameter _).trans
      (a.2.atLine.trans ((congrArg older overExterior).trans (b.2.atLine.symm.trans (opened.proof_decode_parameter _).symm)))
  apply proof_injective opened
  refine Sigma.ext overInterior (PathLine.Member.heq_value overInterior ?_)
  exact (undoSwap reader c.2.value).symm.trans
    ((congrArg (fun square => (data reader).total.restrict square (swapFresh d)) same).trans (undoSwap reader e.2.value))

theorem fullProof_ext (old new : MemberAt (identity reader first next).code)
    (same : ∀ {d} (parameter : scope.total.At d),
      decode reader first next old parameter = decode reader first next new parameter) :
    old.term.name = new.term.name := by
  apply Map.equal_of_apply_eq
  intro d parameter
  exact cube_ext reader first next ((old.atParameter parameter).trans (new.atParameter parameter).symm)
    (congrArg BasedSquare.value (same parameter))

/-- Reconstructing a decoded proof recovers its full native term map. -/
theorem name_read (proof : MemberAt (identity reader first next).code) :
    (name reader first next (read reader first next proof)).term.name = proof.term.name :=
  fullProof_ext reader first next _ _ (decode_name reader first next (read reader first next proof))

section Raw

open SignatureNativeCheckedTorusFreeModel (RawMaps rawIso)
open SignatureNativeCheckedTorusMappingSpaces (original readCell readCell_natural)
open SignatureNativeTorusCells (Loops Cell)
open SignatureNativeTorusCheckedFillers (loopsAt loop ambient filler_result_concat)
open SignatureNativeTorusActualMotive (emitted_value)
open SignatureNativeTorusSquareDecode (fromChecked)

def rawParameter : Map (RawMaps reader) scope.total :=
  ⟨fun cube => cube.val.1, fun _ _ => rfl⟩

/-- A section of the actual torus mapping presheaf along an
    evaluated arity chart. -/
abbrev RawSectionAt {T : Context.{u}} (site : Map T scope.total) :=
  FamilyMap site (rawParameter reader) (Map.identityMap scope.total)

abbrev RawSection := RawSectionAt reader (Map.identityMap scope.total)

section RawAt

variable {T : Context.{u}} (site : Map T scope.total) (raw : RawSectionAt reader site)

private abbrev readRaw := raw.value.thenMap (rawIso reader).backward

private theorem readRaw_parameter {d : Nat} (parameter : T.At d) :
    ((readRaw reader site raw).apply parameter).val.1 = site.apply parameter :=
  raw.over parameter

private def fromRawCell {d : Nat} (parameter : T.At d) : Cell (loopsAt reader false (site.apply parameter)) :=
  readRaw_parameter reader site raw parameter ▸ readCell reader ((readRaw reader site raw).apply parameter)

private theorem cell_transport {d : Nat} {first next : scope.total.At d} (same : first = next)
    (cell : Cell (loopsAt reader false first)) :
    (show Cell (loopsAt reader false next) from same ▸ cell).value = cell.value := by
  cases same
  rfl

private theorem fromRawCell_reads {d : Nat} (parameter : T.At d) :
    (fromRawCell reader site raw parameter).value = (readCell reader ((readRaw reader site raw).apply parameter)).value :=
  cell_transport reader (readRaw_parameter reader site raw parameter) _

private theorem fromRawCell_natural {d e : Nat} (parameter : T.At d) (sub : CubeSub d e) :
    (data reader).total.restrict (fromRawCell reader site raw parameter).value sub.lift.lift =
      (fromRawCell reader site raw (T.restrict parameter sub)).value := by
  rw [fromRawCell_reads, fromRawCell_reads]
  exact (readCell_natural reader ((readRaw reader site raw).apply parameter) sub).trans
    (congrArg (fun value : (original reader).Witnesses.At e => (readCell reader value).value)
      ((readRaw reader site raw).natural parameter sub))

private theorem align_loops {d e : Nat} {parameter : scope.total.At d} {target : scope.total.At e}
    (sub : CubeSub d e) (base : scope.total.restrict parameter sub = target) :
    HEq ((loopsAt reader false parameter).pull sub) (loopsAt reader false target) := by
  subst target
  exact heq_of_eq (Loops.ext ((data reader).point.natural parameter sub)
    ((loop reader false).natural parameter sub) ((loop reader true).natural parameter sub))

private theorem related_names {e : Nat} {firstBase nextBase : scope.total.At e}
    {firstLoops : Loops (data reader).over firstBase} {nextLoops : Loops (data reader).over nextBase}
    (base : firstBase = nextBase) (matched : HEq firstLoops nextLoops)
    (first : Cell firstLoops) (next : Cell nextLoops) (values : first.value = next.value) :
      (first.relation (ambient reader)).value = (next.relation (ambient reader)).value := by
  subst nextBase
  cases eq_of_heq matched
  exact congrArg (fun cell => (cell.relation (ambient reader)).value) (Cell.ext values)

variable (converts : Reflexive host)
  (lower : CheckedComposition reader converts false) (upper : CheckedComposition reader converts true)

private theorem emitted_comp {d : Nat} (side : Bool) (checked : CheckedComposition reader converts side)
    (parameter : scope.total.At d) :
    readLoop reader checked.output parameter = (loopsAt reader side parameter).composite (ambient reader) :=
  (emitted_value reader side converts checked.call checked.output checked.returned parameter).trans
    (filler_result_concat reader side parameter)

/-- The two exact outputs of the written J calls are the ends of the
    globular square obtained from the actual raw torus map at this site. -/
def squaresFromRawAt : SquaresAt reader lower.output upper.output site where
  square point :=
    let relation := (fromRawCell reader site raw point).relation (ambient reader)
    ⟨relation.value, relation.atBase,
      relation.lower.trans (emitted_comp reader converts false lower (site.apply point)).symm,
      relation.upper.trans (emitted_comp reader converts true upper (site.apply point)).symm,
      relation.side⟩
  natural parameter sub := by
    let cell := fromRawCell reader site raw parameter
    let moved := fromRawCell reader site raw (T.restrict parameter sub)
    let base := site.natural parameter sub
    exact (Cell.relation_pull (ambient reader) cell sub).trans
      (related_names reader base (align_loops reader sub base) (cell.pull sub) moved
        (fromRawCell_natural reader site raw parameter sub))

/-- The native name of the actual written final proof after
    substituting the evaluated arity chart. -/
def checkedFromRawAt : MemberAt (site.thenMap (identity reader lower.output upper.output).code) :=
  nameAt reader lower.output upper.output site (squaresFromRawAt reader site raw converts lower upper)


theorem checkedFromRawAt_whole {d : Nat} (point : T.At d) :
    observe reader lower.output upper.output
      ((SignatureLexical.decodedMap site (identity reader lower.output upper.output).code).value.apply
        ((checkedFromRawAt reader site raw converts lower upper).term.name.apply point)) =
      ((squaresFromRawAt reader site raw converts lower upper).square point).value :=
  nameAt_whole reader lower.output upper.output site (squaresFromRawAt reader site raw converts lower upper) point

/-- The full native checker selects the original code, while the raw
    torus map along the site supplies its locally substituted member. -/
def reconstructAt :
    Σ code : Term scope.total russellUniverse.{u},
      {_proof : MemberAt (site.thenMap code.name) // RawTerm.code host scope squareCode = some code} :=
  let first := Classical.choice (SignatureNativeTorusActualMotive.checked_composition reader false converts)
  let next := Classical.choice (SignatureNativeTorusActualMotive.checked_composition reader true converts)
  ⟨Term.named (identity reader first.output next.output).code,
    checkedFromRawAt reader site raw converts first next, code_reads reader converts first next⟩

end RawAt

variable (raw : RawSection reader) (converts : Reflexive host)
  (lower : CheckedComposition reader converts false) (upper : CheckedComposition reader converts true)

/-- The original lexical scope is the identity arity chart. -/
def squaresFromRaw : Squares reader lower.output upper.output :=
  let atSite := squaresFromRawAt reader (Map.identityMap scope.total) raw converts lower upper
  ⟨atSite.square, atSite.natural⟩

/-- The code named by the original checker for the two selected
    written compositions, with the same original structural term. -/
abbrev checkedCode : Term scope.total russellUniverse.{u} :=
  Term.named (identity reader lower.output upper.output).code

theorem checkedCode_reads :
    RawTerm.code host scope squareCode = some (checkedCode reader converts lower upper) :=
  code_reads reader converts lower upper

/-- Reconstruct a native member at the code actually returned by the
    original checker for the last declaration. -/
def checkedFromRaw : MemberAt (checkedCode reader converts lower upper).name :=
  name reader lower.output upper.output (squaresFromRaw reader raw converts lower upper)

theorem checkedFromRaw_exact {d : Nat} (parameter : scope.total.At d) :
    fromChecked reader converts lower upper (checkedCode_reads reader converts lower upper)
      (checkedFromRaw reader raw converts lower upper) parameter =
      (squaresFromRaw reader raw converts lower upper).square parameter :=
  decode_name reader lower.output upper.output (squaresFromRaw reader raw converts lower upper) parameter


/-- Compose the actual checker and raw section directly, selecting the
    two witnesses proved to exist for the original written J calls. -/
def reconstruct :
    Σ code : Term scope.total russellUniverse.{u},
      {_proof : MemberAt code.name // RawTerm.code host scope squareCode = some code} :=
  let first := Classical.choice (SignatureNativeTorusActualMotive.checked_composition reader false converts)
  let next := Classical.choice (SignatureNativeTorusActualMotive.checked_composition reader true converts)
  ⟨checkedCode reader converts first next, checkedFromRaw reader raw converts first next,
    checkedCode_reads reader converts first next⟩


/-- The reconstructed member belongs to the final code of the full
    five-declaration torus signature, starting at its original scope. -/
theorem reconstruct_telescope (initial : Scope.{u}) (host : Host.{u})
    (converts : Reflexive host) (raw : RawSection (SignatureNativeCheckedTorus.prefixRead initial host)) :
    SignatureKaposiKovacsSyntax.checkSignature host initial SignatureNativeCheckedTorus.written =
      some ((SignatureNativeCheckedTorus.loopScope initial).bind (.decoded
        (reconstruct (SignatureNativeCheckedTorus.prefixRead initial host) raw converts).1)) := by
  let found := reconstruct (SignatureNativeCheckedTorus.prefixRead initial host) raw converts
  obtain ⟨code, checked, agrees⟩ := SignatureNativeCheckedTorus.checks initial host converts
  exact agrees.trans (congrArg (fun selected => some ((SignatureNativeCheckedTorus.loopScope initial).bind (.decoded selected)))
    (Option.some.inj (checked.symm.trans found.2.property)))


theorem reconstruct_telescopeAt (initial : Scope.{u}) (host : Host.{u}) (converts : Reflexive host)
    {T : Context.{u}} (site : Map T (SignatureNativeCheckedTorus.loopScope initial).total)
    (raw : RawSectionAt (SignatureNativeCheckedTorus.prefixRead initial host) site) :
    SignatureKaposiKovacsSyntax.checkSignature host initial SignatureNativeCheckedTorus.written =
      some ((SignatureNativeCheckedTorus.loopScope initial).bind (.decoded
        (reconstructAt (SignatureNativeCheckedTorus.prefixRead initial host) site raw converts).1)) := by
  let found := reconstructAt (SignatureNativeCheckedTorus.prefixRead initial host) site raw converts
  obtain ⟨code, checked, agrees⟩ := SignatureNativeCheckedTorus.checks initial host converts
  exact agrees.trans (congrArg (fun selected => some ((SignatureNativeCheckedTorus.loopScope initial).bind (.decoded selected)))
    (Option.some.inj (checked.symm.trans found.2.property)))

end Raw

end
end NatCubical.Glue.Sections.SignatureNativeCheckedTorusProofNames
