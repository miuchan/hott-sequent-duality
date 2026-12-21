import CubicalSignatureNativeTorusHornRequestImage
import CubicalSignatureNativeTorusHornFillerTrajectories

namespace NatCubical.Glue.Sections.SignatureNativeTorusHornWallReads

open BoundSides (CubeSub Dimension)
open SquareAxes (swapFresh)
open SignatureKaposiKovacsSyntax (Host Scope)
open SignatureNativeTorusCompositeSource (PrefixRead)
open SignatureNativeTorusHornReads (ambientBox ambientRead ambientAllowed)
open SignatureNativeTorusCheckedFillers (data ambient)
open SignatureNativeTorusHornFillerTrajectories (clock repeats fill_reads)
open SignatureNativeTorusCheckedHornNames (selected selected_reads wedgeMap fillerMap)
open SignatureNativeTorusHornAttachment (horn hornInclusion boundary Names)
open SignatureNativeTorusHornRequestImage (ambientBox_pull request request_reads request_named evaluate visible guard_iff)
open SignatureNativeNamedPathImage (onto)
open SignatureNativeRawTorusProduct (Wedge geometricSquare)
open SignatureNativePrefixRelativeMapSpaces (Product)
open SignatureNativeUniverseCotensors (join)

universe u

noncomputable section

variable {host : Host.{u}} {scope : Scope.{u}} (reader : PrefixRead host scope)

private def tickOf (sub : CubeSub (d+2) e) : CubeSub 2 e :=
  Fin.cases (sub 1) (fun _ => sub 0)

private def outerOf (sub : CubeSub (d+2) e) : CubeSub d e :=
  fun i => sub i.succ.succ

private theorem splitAxes (sub : CubeSub (d+2) e) :
    (outerOf sub).lift.lift.thenDo ((swapFresh e).thenDo
      (join (n := e) (d := 2) (tickOf sub) (CubeSub.identity : CubeSub e e))) = sub := by
  let after := (swapFresh e).thenDo (join (n := e) (d := 2) (tickOf sub) (CubeSub.identity : CubeSub e e))
  have removes : (CubeSub.weaken : CubeSub e (e+1)).thenDo
      ((CubeSub.weaken : CubeSub (e+1) (e+2)).thenDo after) = CubeSub.identity := rfl
  funext coordinate
  refine Fin.cases rfl (Fin.cases rfl (fun i => ?_)) coordinate
  change (((sub i.succ.succ).subst (CubeSub.weaken : CubeSub e (e+1))).subst
    (CubeSub.weaken : CubeSub (e+1) (e+2))).subst after = sub i.succ.succ
  rw [Dimension.subst_compose _ (CubeSub.weaken : CubeSub (e+1) (e+2)), Dimension.subst_compose,
    removes, Dimension.subst_identity]

private theorem probe_request (order : Bool) {d e : Nat} (p : scope.total.At d) (sub : CubeSub (d+2) e) :
    ((request reader order).apply (geometricSquare.{u}.backward.apply ⟨Quot.mk _ (tickOf sub)⟩,
      scope.total.restrict p (outerOf sub))).val = (ambientBox reader order p).pull sub := by
  let outer := outerOf sub
  let params := scope.total.restrict p outer
  let after := (swapFresh e).thenDo (join (n := e) (d := 2) (tickOf sub) (CubeSub.identity : CubeSub e e))
  refine (request_named reader order params (tickOf sub)).trans ?_
  change (ambientBox reader order params).pull after = (ambientBox reader order p).pull sub
  rw [← ambientBox_pull reader order p outer, Box.pull_compose, splitAxes]

private theorem guarded_output (order : Bool) {d e : Nat} (p : scope.total.At d) (sub : CubeSub (d+2) e)
    (active : (ambientBox reader order p).extent.holds sub) :
    ∃ probe : (Product Wedge.{u} scope.total).At e,
      (data reader).total.restrict (ambientRead reader order p) sub = (wedgeMap reader).apply probe := by
  let tick := geometricSquare.{u}.backward.apply ⟨Quot.mk _ (tickOf sub)⟩
  let params := scope.total.restrict p (outerOf sub)
  have reads := probe_request reader order p sub
  have onHorn : horn.{u}.Holds tick := by
    apply (guard_iff reader order tick params).mp
    change (((request reader order).apply (tick, params)).val).extent.holds CubeSub.identity
    rw [reads]
    change (ambientBox reader order p).extent.holds (sub.thenDo CubeSub.identity)
    rwa [cube_right_identity]
  have comp := (congrArg (fun f => f.apply (tick, params)) (request_reads reader order)).symm
  have substituted : (data reader).total.restrict (ambientRead reader order p) sub =
      (fillerMap reader order).apply (tick, params) := by
    exact ((ambient reader).natural (ambientBox reader order p) (ambientAllowed reader order p) sub).trans
      (((ambient reader).compose_equal reads.symm _ _).trans comp.symm)
  let wedgePoint := ((boundary order).apply ⟨tick, onHorn⟩, params)
  let names := Names.read (selected reader)
  have attaches := congrArg (fun f => f.apply (⟨tick, onHorn⟩, params)) (names.agrees order)
  have wedgeEq := congrArg (fun value => value.onWedge.apply wedgePoint) (selected_reads reader)
  have fillerEq := congrArg (fun value => (value.onFiller order).apply (tick, params)) (selected_reads reader)
  exact ⟨wedgePoint, substituted.trans (fillerEq.symm.trans (attaches.symm.trans wedgeEq))⟩

/-- The cap of each original expanded J box is a read of the original
    wedge, including all exterior parameters. -/
theorem cap_read (order : Bool) {d : Nat} (p : scope.total.At d) :
    ∃ point : (Product Wedge.{u} scope.total).At (d+2),
      (ambientBox reader order p).cap = (wedgeMap reader).apply point := by
  let box := ambientBox reader order p
  let allowed := ambientAllowed reader order p
  let sub := (clock d).thenDo (CubeSub.close false)
  have active : box.extent.holds sub := by
    change (box.pull (clock d)).extent.holds (CubeSub.close false)
    rw [← repeats reader order p]
    exact .inl (Extent.newest_close_active (d+2) false)
  obtain ⟨point, output⟩ := guarded_output reader order p sub active
  refine ⟨point, ((ambient reader).cchmFilling.lower box allowed).symm.trans ?_⟩
  exact (congrArg (fun value => (data reader).total.restrict value (CubeSub.close false))
    (fill_reads reader order p)).trans (((data reader).total.compose _ _ _).trans output)

/-- The side consists of whole lines in the same original wedge, even
    at probes with connections and identified clocks. -/
theorem tube_read (order : Bool) {d e : Nat} (p : scope.total.At d)
    (sub : CubeSub (d+2) e) (active : (ambientBox reader order p).extent.holds sub) :
    ∃ point : (Product Wedge.{u} scope.total).At (e+1),
      (ambientBox reader order p).side.value sub active = (wedgeMap reader).apply point := by
  let box := ambientBox reader order p
  let allowed := ambientAllowed reader order p
  let probe := (clock d).thenDo sub.lift
  have visible : box.extent.holds probe := by
    change (box.pull (clock d)).extent.holds sub.lift
    rw [← repeats reader order p]
    apply Or.inr
    change box.extent.holds (CubeSub.weaken.thenDo sub.lift)
    rw [weaken_lift]
    exact box.extent.stable active CubeSub.weaken
  obtain ⟨point, output⟩ := guarded_output reader order p probe visible
  refine ⟨point, ((ambient reader).cchmFilling.onSide box allowed sub active).symm.trans ?_⟩
  exact (congrArg (fun value => (data reader).total.restrict value sub.lift)
    (fill_reads reader order p)).trans (((data reader).total.compose _ _ _).trans output)

end

end NatCubical.Glue.Sections.SignatureNativeTorusHornWallReads
