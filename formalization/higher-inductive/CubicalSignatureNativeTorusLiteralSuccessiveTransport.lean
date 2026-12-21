import CubicalSignatureNativeTorusNamedSquareMotion
import CubicalSignatureNativeTorusSuccessivePastingAlgebra
import CubicalSignatureNativeTorusSuccessiveEndpoints
import CubicalSignatureNativeTorusProtectedRelationComposition

namespace NatCubical.Glue.Sections.SignatureNativeTorusLiteralSuccessiveTransport

open BoundSides (CubeSub)
open SignatureIdentityCompiler (Context)
open SignatureNativeTorusCells (BasedSquare)
open SignatureNativeTorusCells.BasedSquare (Motion)
open SignatureNativeTorusCheckedFillers (data ambient)
open SignatureNativeTorusSquareDecode (identity readLoop)
open SignatureNativeTorusJComposition (Site Arrow compare checked_end sameEnds pushedFirst pushedFirst_join upper)
open SignatureNativeTorusJTransport (imageRelation)
open SignatureNativeTorusProtectedFreeFace (square square_natural endEdge)
open SignatureNativeTorusProtectedFillers (hornUniform)
open SignatureNativeTorusDeclaredRelationCoherence (paste paste_pull paste_same)
open SignatureNativeCheckedTorusProofNames (Square SquaresAt nameAt nameCube)
open SignatureNativeTorusNamedSquareMotion (readAt readAt_name nameMotion nameMotion_end named_endpoint decoded)

universe u

noncomputable section

variable {S : Context.{u}}

private abbrev E (site : Site S) := (data site.reader).total
private abbrev atPoint (site : Site S) {d : Nat} (point : S.At d) := (data site.reader).point.apply (site.parameter.apply point)
private abbrev emits (site : Site S) (order : Bool) {d : Nat} (point : S.At d) :=
  readLoop site.reader (site.checked order).output (site.parameter.apply point)
private abbrev proofCode (site : Site S) := (identity site.reader (site.checked false).output (site.checked true).output).code

private abbrev Squares (site : Site S) := SquaresAt site.reader (site.checked false).output (site.checked true).output site.parameter

section Once

variable {first last : Site S} (f : Arrow first last)

private def endpoint (order : Bool) {d : Nat} (point : S.At d) :
    BasedSquare (data last.reader).over (last.parameter.apply point) (atPoint last point)
      (f.value.value.apply (emits first order point)) (emits last order point) :=
  let original := square last order (compare f order) point
  ⟨original.value, original.atBase,
    original.lower.trans (checked_end f order false point), original.upper.trans (checked_end f order true point), original.side⟩

private abbrev image (source : Squares first) {d : Nat} (point : S.At d) :=
  imageRelation first.reader last.reader first.parameter last.parameter f.value f.reads first.converts first.checked source point

private theorem image_natural (source : Squares first) {d e : Nat} (point : S.At d) (sub : CubeSub d e) :
    (E last).restrict (image f source point).value sub.lift.lift = (image f source (S.restrict point sub)).value :=
  (f.value.value.natural _ sub.lift.lift).trans (congrArg f.value.value.apply (source.natural point sub))

private theorem point_natural {d e : Nat} (site : Site S) (point : S.At d) (sub : CubeSub d e) :
    (E site).restrict (atPoint site point) sub = atPoint site (S.restrict point sub) :=
  ((data site.reader).point.natural (site.parameter.apply point) sub).trans
    (congrArg (data site.reader).point.apply (site.parameter.natural point sub))

/-- The selected J transport at one checked arrow, using the actual
    emitted fillers at both ends and the whole source proof square. -/
def transport (source : Squares first) : Squares last where
  square point := paste (ambient last.reader) (endpoint f false point) (image f source point) (endpoint f true point)
  natural point sub := paste_pull (ambient last.reader) sub (last.parameter.natural point sub) (point_natural last point sub)
    _ _ _ _ _ _ (square_natural last false (compare f false) point sub) (image_natural f source point sub)
    (square_natural last true (compare f true) point sub)

/-- Name the result in the original target proof family at the given
    exterior parameter. -/
abbrev named (source : Squares first) := nameAt last.reader (last.checked false).output (last.checked true).output
  last.parameter (transport f source)

end Once

section Twice

variable {first middle last : Site S} (f : Arrow first middle) (g : Arrow middle last) (source : Squares first)

private abbrev readMiddle := readAt middle.reader (middle.checked false).output (middle.checked true).output middle.parameter
  (named f source)

/-- Apply the same selected J transport to the decoded intermediate
    member actually named by the first application. -/
abbrev successive := named g (readMiddle f source)

private theorem base_reads {d : Nat} (point : S.At d) :
    g.base.apply (middle.parameter.apply point) = last.parameter.apply point :=
  congrArg (fun map => map.apply point) g.reads.index

private theorem point_reads {d : Nat} (point : S.At d) :
    g.value.value.apply (atPoint middle point) = atPoint last point :=
  congrArg (fun map => map.apply point) g.reads.point

private abbrev nextEndpoint (order : Bool) {d : Nat} (point : S.At d) :=
  BasedSquare.changeBase (base_reads g point).symm (point_reads g point).symm (endpoint g order point)

private abbrev sourceKan := ambient middle.reader
private abbrev targetKan := ambient last.reader

private abbrev successiveSquare {d : Nat} (point : S.At d) := BasedSquare.changeBase (base_reads g point) (point_reads g point)
  (SignatureNativeTorusSuccessivePastingAlgebra.successive g.value (sourceKan (middle := middle)) (targetKan (last := last))
    (endpoint f false point) (image f source point) (endpoint f true point)
    (nextEndpoint g false point) (nextEndpoint g true point))

private theorem literal_successive_value {d : Nat} (point : S.At d) :
    ((transport g (readMiddle f source)).square point).value = (successiveSquare f g source point).value := by
  apply paste_same (targetKan (last := last)) (base_reads g point).symm (point_reads g point).symm
    (endpoint g false point) (image g (readMiddle f source) point) (endpoint g true point)
    (nextEndpoint g false point) (BasedSquare.postcompose g.value ((transport f source).square point))
    (nextEndpoint g true point) rfl _ rfl
  exact congrArg g.value.value.apply (readAt_name middle.reader (middle.checked false).output (middle.checked true).output
    middle.parameter (transport f source) point)

private abbrev SquareFamily (site : Site S) := ∀ {d : Nat} (point : S.At d),
  Square site.reader (site.checked false).output (site.checked true).output (site.parameter.apply point)

private abbrev projection (site : Site S) := (Russell.decodeFibrant (proofCode site)).family.projection

private structure NamedChain (site : Site S) (start finish : SquareFamily site) where
  line : RelativeMapHomotopy site.parameter (projection site)
  ends : ∀ side {d : Nat} (point : S.At d), (line.atEnd side).value.apply point =
    nameCube site.reader (site.checked false).output (site.checked true).output (if side then finish point else start point)

private def nameStage {start finish : SquareFamily last} (family : ∀ {d : Nat} (point : S.At d), Motion (start point) (finish point))
    (uniform : ∀ {d e : Nat} (point : S.At d) (sub : CubeSub d e),
      (E last).restrict (family point).cube.value sub.lift.lift.lift = (family (S.restrict point sub)).cube.value) :
    NamedChain last start finish :=
  ⟨nameMotion last.reader (last.checked false).output (last.checked true).output last.parameter start finish family uniform,
    nameMotion_end last.reader (last.checked false).output (last.checked true).output last.parameter start finish family uniform⟩

private def NamedChain.thenDo {site : Site S} {start middle finish : SquareFamily site}
    (first : NamedChain site start middle) (next : NamedChain site middle finish) : NamedChain site start finish := by
  let joins : first.line.atEnd true = next.line.atEnd false := FamilyMap.equal_of_value_eq fun point =>
    (first.ends true point).trans (next.ends false point).symm
  let kan := (Russell.decodeFibrant (proofCode site)).kan
  refine ⟨RelativeMapHomotopy.concatenate kan first.line next.line joins, ?_⟩
  intro side d point
  cases side
  · exact (congrArg (fun map => map.value.apply point)
      (RelativeMapHomotopy.concatenate_left kan first.line next.line joins)).trans (first.ends false point)
  · exact (congrArg (fun map => map.value.apply point)
      (RelativeMapHomotopy.concatenate_right kan first.line next.line joins)).trans (next.ends true point)

private abbrev movedMotion {d : Nat} (point : S.At d) {a b : (E last).At (d+1)}
    {start finish : BasedSquare (data last.reader).over (g.base.apply (middle.parameter.apply point))
      (g.value.value.apply (atPoint middle point)) a b} (motion : Motion start finish) :=
  motion.changeBase (base_reads g point) (point_reads g point)

private theorem endpoint_natural {A B : Site S} (arrow : Arrow A B) (order : Bool) {d e : Nat} (point : S.At d)
    (sub : CubeSub d e) : (E B).restrict (endpoint arrow order point).value sub.lift.lift =
    (endpoint arrow order (S.restrict point sub)).value := square_natural B order (compare arrow order) point sub

open SignatureNativeTorusSuccessivePastingAlgebra (distributeFirst distributeLast associateFirst associateLast associateBoth reverseFirst
  distributeFirst_natural distributeLast_natural associateFirst_natural associateLast_natural associateBoth_natural reverseFirst_natural)

private def distributeFirstStage := nameStage (last := last)
  (fun point => movedMotion g point (distributeFirst g.value (sourceKan (middle := middle)) (targetKan (last := last))
    (endpoint f false point) (image f source point) (endpoint f true point) (nextEndpoint g false point) (nextEndpoint g true point)))
  (fun point sub => distributeFirst_natural g.value (sourceKan (middle := middle)) (targetKan (last := last))
    (endpoint f false point) (image f source point) (endpoint f true point) (nextEndpoint g false point) (nextEndpoint g true point) sub
    (endpoint f false (S.restrict point sub)) (image f source (S.restrict point sub)) (endpoint f true (S.restrict point sub))
    (nextEndpoint g false (S.restrict point sub)) (nextEndpoint g true (S.restrict point sub))
    (middle.parameter.natural point sub) (endpoint_natural f false point sub) (image_natural f source point sub)
    (endpoint_natural f true point sub) (endpoint_natural g false point sub) (endpoint_natural g true point sub))

private def distributeLastStage := nameStage (last := last)
  (fun point => movedMotion g point (distributeLast g.value (sourceKan (middle := middle)) (targetKan (last := last))
    (endpoint f false point) (image f source point) (endpoint f true point) (nextEndpoint g false point) (nextEndpoint g true point)))
  (fun point sub => distributeLast_natural g.value (sourceKan (middle := middle)) (targetKan (last := last))
    (endpoint f false point) (image f source point) (endpoint f true point) (nextEndpoint g false point) (nextEndpoint g true point) sub
    (endpoint f false (S.restrict point sub)) (image f source (S.restrict point sub)) (endpoint f true (S.restrict point sub))
    (nextEndpoint g false (S.restrict point sub)) (nextEndpoint g true (S.restrict point sub))
    (middle.parameter.natural point sub) (endpoint_natural f false point sub) (image_natural f source point sub)
    (endpoint_natural f true point sub) (endpoint_natural g false point sub) (endpoint_natural g true point sub))

private def associateFirstStage := nameStage (last := last)
  (fun point => movedMotion g point (associateFirst g.value (targetKan (last := last))
    (endpoint f false point) (image f source point) (endpoint f true point) (nextEndpoint g false point) (nextEndpoint g true point)
    ((data middle.reader).atPoint (middle.parameter.apply point))))
  (fun point sub => associateFirst_natural g.value (targetKan (last := last))
    (endpoint f false point) (image f source point) (endpoint f true point) (nextEndpoint g false point) (nextEndpoint g true point)
    ((data middle.reader).atPoint (middle.parameter.apply point)) sub
    (endpoint f false (S.restrict point sub)) (image f source (S.restrict point sub)) (endpoint f true (S.restrict point sub))
    (nextEndpoint g false (S.restrict point sub)) (nextEndpoint g true (S.restrict point sub))
    (middle.parameter.natural point sub) (point_natural middle point sub)
    (endpoint_natural f false point sub) (image_natural f source point sub) (endpoint_natural f true point sub)
    (endpoint_natural g false point sub) (endpoint_natural g true point sub)
    ((data middle.reader).atPoint (middle.parameter.apply (S.restrict point sub))))

private def associateLastStage := nameStage (last := last)
  (fun point => movedMotion g point (associateLast g.value (targetKan (last := last))
    (endpoint f false point) (image f source point) (endpoint f true point) (nextEndpoint g false point) (nextEndpoint g true point)
    ((data middle.reader).atPoint (middle.parameter.apply point))))
  (fun point sub => associateLast_natural g.value (targetKan (last := last))
    (endpoint f false point) (image f source point) (endpoint f true point) (nextEndpoint g false point) (nextEndpoint g true point)
    ((data middle.reader).atPoint (middle.parameter.apply point)) sub
    (endpoint f false (S.restrict point sub)) (image f source (S.restrict point sub)) (endpoint f true (S.restrict point sub))
    (nextEndpoint g false (S.restrict point sub)) (nextEndpoint g true (S.restrict point sub))
    (middle.parameter.natural point sub) (point_natural middle point sub)
    (endpoint_natural f false point sub) (image_natural f source point sub) (endpoint_natural f true point sub)
    (endpoint_natural g false point sub) (endpoint_natural g true point sub)
    ((data middle.reader).atPoint (middle.parameter.apply (S.restrict point sub))))

private def associateBothStage := nameStage (last := last)
  (fun point => movedMotion g point (associateBoth g.value (targetKan (last := last))
    (endpoint f false point) (image f source point) (endpoint f true point) (nextEndpoint g false point) (nextEndpoint g true point)
    ((data middle.reader).atPoint (middle.parameter.apply point))))
  (fun point sub => associateBoth_natural g.value (targetKan (last := last))
    (endpoint f false point) (image f source point) (endpoint f true point) (nextEndpoint g false point) (nextEndpoint g true point)
    ((data middle.reader).atPoint (middle.parameter.apply point)) sub
    (endpoint f false (S.restrict point sub)) (image f source (S.restrict point sub)) (endpoint f true (S.restrict point sub))
    (nextEndpoint g false (S.restrict point sub)) (nextEndpoint g true (S.restrict point sub))
    (middle.parameter.natural point sub) (point_natural middle point sub)
    (endpoint_natural f false point sub) (image_natural f source point sub) (endpoint_natural f true point sub)
    (endpoint_natural g false point sub) (endpoint_natural g true point sub)
    ((data middle.reader).atPoint (middle.parameter.apply (S.restrict point sub))))

private def reverseFirstStage := nameStage (last := last)
  (fun point => movedMotion g point (reverseFirst g.value (targetKan (last := last))
    (endpoint f false point) (image f source point) (endpoint f true point) (nextEndpoint g false point) (nextEndpoint g true point)
    ((data middle.reader).atPoint (middle.parameter.apply point))))
  (fun point sub => reverseFirst_natural g.value (targetKan (last := last))
    (endpoint f false point) (image f source point) (endpoint f true point) (nextEndpoint g false point) (nextEndpoint g true point)
    ((data middle.reader).atPoint (middle.parameter.apply point)) sub
    (endpoint f false (S.restrict point sub)) (image f source (S.restrict point sub)) (endpoint f true (S.restrict point sub))
    (nextEndpoint g false (S.restrict point sub)) (nextEndpoint g true (S.restrict point sub))
    (middle.parameter.natural point sub) (point_natural middle point sub)
    (endpoint_natural f false point sub) (image_natural f source point sub) (endpoint_natural f true point sub)
    (endpoint_natural g false point sub) (endpoint_natural g true point sub)
    ((data middle.reader).atPoint (middle.parameter.apply (S.restrict point sub))))

private def algebraStages := (((((distributeFirstStage f g source).thenDo (distributeLastStage f g source)).thenDo
  (associateFirstStage f g source)).thenDo (associateLastStage f g source)).thenDo
  (associateBothStage f g source)).thenDo (reverseFirstStage f g source)

private abbrev incoming (order : Bool) {d : Nat} (point : S.At d) := (f.thenDo g).value.value.apply (emits first order point)

private theorem successive_edge (order side : Bool) {d : Nat} (point : S.At d) :
    endEdge last order (SignatureNativeTorusJComposition.successive f g order) side point =
      if side then emits last order point else incoming f g order point :=
  (congrArg (fun map => upper last (map.apply point)) (sameEnds f g order side).symm).trans
    (checked_end (f.thenDo g) order side point)

private theorem pushed_edge (order : Bool) {d : Nat} (point : S.At d) :
    endEdge last order (pushedFirst f g order) false point = incoming f g order point :=
  (congrArg (fun map => upper last (map.value.apply point))
    (RelativeMapHomotopy.concatenate_left (hornUniform (data last.reader).over (ambient last.reader)).kan
      (pushedFirst f g order) (compare g order) (pushedFirst_join f g order))).symm.trans
    (successive_edge f g order false point)

private def successiveEndpoint (order : Bool) {d : Nat} (point : S.At d) : BasedSquare (data last.reader).over
    (last.parameter.apply point) (atPoint last point) (incoming f g order point) (emits last order point) :=
  let read := square last order (SignatureNativeTorusJComposition.successive f g order) point
  ⟨read.value, read.atBase, read.lower.trans (successive_edge f g order false point),
    read.upper.trans (successive_edge f g order true point), read.side⟩

private def pastedEndpoint (order : Bool) {d : Nat} (point : S.At d) : BasedSquare (data last.reader).over
    (last.parameter.apply point) (atPoint last point) (incoming f g order point) (emits last order point) :=
  let read := SignatureNativeTorusSuccessiveEndpoints.endpointPaste f g order point
  ⟨read.value, read.atBase, read.lower.trans (pushed_edge f g order point),
    read.upper.trans (checked_end g order true point), read.side⟩

private def groupedEndpoint (order : Bool) {d : Nat} (point : S.At d) : BasedSquare (data last.reader).over
    (last.parameter.apply point) (atPoint last point) (incoming f g order point) (emits last order point) :=
  BasedSquare.changeBase (base_reads g point) (point_reads g point)
    ((BasedSquare.postcompose g.value (endpoint f order point)).thenDo (targetKan (last := last)) (nextEndpoint g order point))

private def alignedNext (order : Bool) {d : Nat} (point : S.At d) : BasedSquare (data last.reader).over
    (last.parameter.apply point) (atPoint last point) (endEdge last order (pushedFirst f g order) true point)
    (endEdge last order (compare g order) true point) :=
  let read := square last order (compare g order) point
  ⟨read.value, read.atBase,
    read.lower.trans (congrArg (fun map => upper last (map.value.apply point)) (pushedFirst_join f g order)).symm,
    read.upper, read.side⟩

private theorem groupedEndpoint_reads (order : Bool) {d : Nat} (point : S.At d) :
    (groupedEndpoint f g order point).value = (pastedEndpoint f g order point).value :=
  Motion.thenDo_same (targetKan (last := last)) (base_reads g point) (BasedSquare.postcompose g.value (endpoint f order point))
    (nextEndpoint g order point) (square last order (pushedFirst f g order) point) (alignedNext f g order point)
    (SignatureNativeTorusSuccessiveEndpoints.first_free_face f g order point).symm rfl

private def finalEndpointMotion (order : Bool) {d : Nat} (point : S.At d) :
    Motion (groupedEndpoint f g order point) (successiveEndpoint f g order point) :=
  Motion.fromLeading (SignatureNativeTorusSuccessiveEndpoints.comparison f g order point)
    (SignatureNativeTorusSuccessiveEndpoints.comparison_at f g order point)
    (fun side => by
      cases side
      · exact (SignatureNativeTorusSuccessiveEndpoints.comparison_zero f g order point).trans (groupedEndpoint_reads f g order point).symm
      · exact SignatureNativeTorusSuccessiveEndpoints.comparison_one f g order point)
    (fun side => by
      cases side
      · exact (SignatureNativeTorusSuccessiveEndpoints.comparison_end f g order false point).trans
          (congrArg (fun edge => (E last).restrict edge CubeSub.weaken) (pushed_edge f g order point))
      · exact (SignatureNativeTorusSuccessiveEndpoints.comparison_end f g order true point).trans
          (congrArg (fun edge => (E last).restrict edge CubeSub.weaken) (checked_end g order true point)))
    (fun side => SignatureNativeTorusSuccessiveEndpoints.comparison_side f g order side point)

private theorem finalEndpoint_natural (order : Bool) {d e : Nat} (point : S.At d) (sub : CubeSub d e) :
    (E last).restrict (finalEndpointMotion f g order point).cube.value sub.lift.lift.lift =
      (finalEndpointMotion f g order (S.restrict point sub)).cube.value :=
  Motion.leading_value_natural sub _ _ (SignatureNativeTorusSuccessiveEndpoints.comparison_natural f g order point sub)

private def protectedStage := nameStage (last := last)
  (fun point => (finalEndpointMotion f g false point).reverseSquares.thenDo (targetKan (last := last))
    ((Motion.constant (image (f.thenDo g) source point)).thenDo (targetKan (last := last)) (finalEndpointMotion f g true point)))
  (fun point sub => by
    refine Motion.thenDo_natural _ (targetKan (last := last)) sub (last.parameter.natural point sub) _ _ _ ?_ ?_
    · exact Motion.reverseSquares_natural _ sub _ (finalEndpoint_natural f g false point sub)
    · refine Motion.thenDo_natural _ (targetKan (last := last)) sub (last.parameter.natural point sub) _ _ _ ?_ ?_
      · exact Motion.constant_natural sub _ _ (image_natural (f.thenDo g) source point sub)
      · exact finalEndpoint_natural f g true point sub)

private def NamedChain.relabel {site : Site S} {start finish start' finish' : SquareFamily site}
    (chain : NamedChain site start finish) (first : ∀ {d : Nat} (point : S.At d), start point = start' point)
    (last : ∀ {d : Nat} (point : S.At d), finish point = finish' point) : NamedChain site start' finish' where
  line := chain.line
  ends := by
    intro side d point
    cases side
    · exact (chain.ends false point).trans (congrArg (nameCube site.reader (site.checked false).output (site.checked true).output)
        (first point))
    · exact (chain.ends true point).trans (congrArg (nameCube site.reader (site.checked false).output (site.checked true).output)
        (last point))

private def stagedProofChain := (algebraStages f g source).thenDo ((protectedStage f g source).relabel
  (fun point => BasedSquare.ext (paste_same (targetKan (last := last)) (base_reads g point).symm (point_reads g point).symm
    (groupedEndpoint f g false point) (image (f.thenDo g) source point) (groupedEndpoint f g true point)
    _ (BasedSquare.postcompose g.value (image f source point)) _ rfl rfl rfl))
  (fun _ => rfl))

/-- The literal twice-named proof is homotopic, in the exact written
    target proof family, to transport by its two successive J tracks. -/
abbrev successiveToStaged := (stagedProofChain f g source).line

theorem successiveToStaged_zero : ((successiveToStaged f g source).atEnd false).value =
    decoded last.reader (last.checked false).output (last.checked true).output last.parameter (successive f g source) := by
  apply Map.equal_of_apply_eq
  intro d point
  exact ((stagedProofChain f g source).ends false point).trans
    ((congrArg (nameCube last.reader (last.checked false).output (last.checked true).output)
      (BasedSquare.ext (literal_successive_value f g source point).symm)).trans
      (named_endpoint last.reader (last.checked false).output (last.checked true).output last.parameter
        (transport g (readMiddle f source)) point))

theorem successiveToStaged_one : ((successiveToStaged f g source).atEnd true).value =
    decoded last.reader (last.checked false).output (last.checked true).output last.parameter
      (SignatureNativeTorusProtectedRelationComposition.proof f g source true) := by
  apply Map.equal_of_apply_eq
  intro d point
  exact ((stagedProofChain f g source).ends true point).trans
    (named_endpoint last.reader (last.checked false).output (last.checked true).output last.parameter
      (SignatureNativeTorusProtectedRelationComposition.transport f g source true) point)

private theorem join_staged :
    (SignatureNativeTorusProtectedRelationComposition.proofHomotopy f g source).atEnd true =
      (successiveToStaged f g source).reverse.atEnd false := by
  apply FamilyMap.equal_of_value_eq
  intro d point
  exact (congrArg (fun map => map.apply point) (SignatureNativeTorusProtectedRelationComposition.proofHomotopy_end f g source true)).trans
    (((successiveToStaged f g source).reverse_end point false).trans
      (congrArg (fun map => map.apply point) (successiveToStaged_one f g source))).symm

/-- Compare the named proof obtained along the actual composite J
    arrow with the literal twice-named result of the selected J transport. -/
def comparison : RelativeMapHomotopy last.parameter (projection last) :=
  RelativeMapHomotopy.concatenate (Russell.decodeFibrant (proofCode last)).kan
    (SignatureNativeTorusProtectedRelationComposition.proofHomotopy f g source) (successiveToStaged f g source).reverse
    (join_staged f g source)

private theorem direct_reads :
    decoded last.reader (last.checked false).output (last.checked true).output last.parameter
        (SignatureNativeTorusProtectedRelationComposition.proof f g source false) =
      decoded last.reader (last.checked false).output (last.checked true).output last.parameter (named (f.thenDo g) source) := by
  apply Map.equal_of_apply_eq
  intro d point
  exact (named_endpoint last.reader (last.checked false).output (last.checked true).output last.parameter
    (SignatureNativeTorusProtectedRelationComposition.transport f g source false) point).symm.trans
      (named_endpoint last.reader (last.checked false).output (last.checked true).output last.parameter
        (transport (f.thenDo g) source) point)

theorem comparison_end (side : Bool) : ((comparison f g source).atEnd side).value =
    if side then decoded last.reader (last.checked false).output (last.checked true).output last.parameter (successive f g source)
    else decoded last.reader (last.checked false).output (last.checked true).output last.parameter (named (f.thenDo g) source) := by
  cases side
  · exact (congrArg FamilyMap.value (RelativeMapHomotopy.concatenate_left _ _ _ (join_staged f g source))).trans
      ((SignatureNativeTorusProtectedRelationComposition.proofHomotopy_end f g source false).trans (direct_reads f g source))
  · apply Map.equal_of_apply_eq
    intro d point
    exact (congrArg (fun map => map.value.apply point) (RelativeMapHomotopy.concatenate_right _ _ _ (join_staged f g source))).trans
      (((successiveToStaged f g source).reverse_end point true).trans
        (congrArg (fun map => map.apply point) (successiveToStaged_zero f g source)))

end Twice

section Native

attribute [local irreducible] SignatureNativeCheckedTorusFifthModels.checkedReader

open SignatureKaposiKovacsSyntax (Host Scope)
open SignatureNativeMixedPrefixes (Prefix)
open SignatureNativeCheckedTorusPrefix (installed)
open SignatureNativeTorusCompositeSource (Reflexive)
open SignatureNativeCheckedTorusFifthCoherentTransport (nativeMove)
open SignatureNativeCheckedTorusJComposition (nativeArity nativeArrowAt nativeDirect nativeDirect_comp)

variable {K : Context.{u}} {P : Prefix K} {scope : Scope.{u}}
  (site : SignatureNativePrefixLexicalSites.Site P.paths scope) (host : Host.{u}) (converts : Reflexive host)
  {X Y Z : (installed site host converts).models.Obj}
  (first : (installed site host converts).models.Hom X Y) (next : (installed site host converts).models.Hom Y Z)
  (exterior : Map S (nativeArity site host converts X))

private abbrev nativeFirst := nativeArrowAt site host converts first exterior
private abbrev nativeNext := nativeArrowAt site host converts next (exterior.thenMap (nativeMove site host converts first).base)
private abbrev sourceOf {first last : Site S} (_ : Arrow first last) := first

variable (source : Squares (sourceOf (nativeFirst site host converts first exterior)))

abbrev nativeSuccessive := successive (nativeFirst site host converts first exterior) (nativeNext site host converts first next exterior) source

abbrev nativeComparison := comparison (nativeFirst site host converts first exterior) (nativeNext site host converts first next exterior) source

abbrev nativeComparison_end (side : Bool) := comparison_end
  (nativeFirst site host converts first exterior) (nativeNext site host converts first next exterior) source side

abbrev nativeComparison_natural {d e : Nat} (point : S.At d) (sub : CubeSub d e) :=
  (nativeComparison site host converts first next exterior source).natural point sub

theorem nativeComposite_reads : nativeDirect site host converts first next exterior =
    (nativeFirst site host converts first exterior).thenDo (nativeNext site host converts first next exterior) :=
  nativeDirect_comp site host converts first next exterior

end Native

end
end NatCubical.Glue.Sections.SignatureNativeTorusLiteralSuccessiveTransport
