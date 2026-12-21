import CubicalSignatureSimplicialHornSequence
import CubicalSignatureSimplicialPullbackSequence

namespace NatCubical.Glue.Sections.SignatureSimplicialTelescopeExtension

open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels
open RoofLocalization (Inverse)
open GuardedCarrierReflection (composeInverse)
open SignatureSimplicialRealization (Simplicial)
open SignatureSimplicialFiltrationLifting (Square Lifts)
open SignatureSimplicialDependentSections (pullback left right pullbackLeftLifts)
open SignatureSimplicialTrivialExtension (Extension Trivial)
open SignatureSimplicialSequence (Chain)
open SignatureSimplicialHornSequence (colimitKan)
open SignatureSimplicialPullbackSequence (pullChain pullColimit pullColimitInverse pullColimit_reads)

universe u

noncomputable section

variable {A B P X : Simplicial.{u}}

/-- Actual left lifting against every ordinary Kan fibration. -/
abbrev Anodyne (i : Simplicial.Map A B) :=
  ∀ {E T : Simplicial.{u}} (test : Simplicial.Map E T), SignatureSimplicialHorn.Kan test → Lifts i test

private def swap {E : Simplicial.{u}} (i : Simplicial.Map A B) (q : Simplicial.Map E B) :
    Simplicial.Map (pullback i q) (pullback q i) :=
  ⟨fun point => ⟨(point.val.2, point.val.1), point.property.symm⟩, fun _ _ => rfl⟩

private def swapInverse {E : Simplicial.{u}} (i : Simplicial.Map A B) (q : Simplicial.Map E B) :
    Inverse (E := Simplicial.category) (swap i q) := ⟨swap q i, rfl, rfl⟩

private def trivialSection (r : Simplicial.Map P X) (trivial : Trivial r) :
    {sectionMap : Simplicial.Map X P // sectionMap.thenMap r = Simplicial.Map.identity X} := by
  let void : Simplicial.{u} := Simplicial.constant PEmpty
  let empty : Simplicial.Map void X := ⟨fun p => p.elim, fun _ p => p.elim⟩
  let top : Simplicial.Map void P := ⟨fun p => p.elim, fun _ p => p.elim⟩
  let found := trivial empty (fun _ p _ _ => p.elim) ⟨top, Simplicial.Map.identity X, Simplicial.Map.ext fun p => p.elim⟩
  exact ⟨found.map, found.readsBottom⟩

private def liftOfStrictInverse {U V E T : Simplicial.{u}} {i : Simplicial.Map U V}
    (inverse : Inverse (E := Simplicial.category) i) (q : Simplicial.Map E T) : Lifts i q :=
  Lifts.alongInverse i inverse.inv inverse.forward_inv inverse.inv_forward

variable (i : Simplicial.Map A B) (p : Simplicial.Map X A) (r : Simplicial.Map P X)

/-- A fibration extension transfers through a trivial retract of its
    restriction. The extended endomorphism is iterated in a telescope;
    on the original base its exact transition is the split projection. -/
def extendTrivialRetract (anodyne : Anodyne i) (trivial : Trivial r) (extension : Extension i (r.thenMap p)) : Extension i p := by
  let s := (trivialSection r trivial).val
  have split : s.thenMap r = Simplicial.Map.identity X := (trivialSection r trivial).property
  let idem := r.thenMap s
  let q := extension.projection
  let embed := extension.into.thenMap (right i q)
  have embedOver : embed.thenMap q = (r.thenMap p).thenMap i := by
    have square : (right i q).thenMap q = (left i q).thenMap i :=
      Simplicial.Map.ext fun point => point.property.symm
    exact (congrArg extension.into.thenMap square).trans (congrArg (·.thenMap i) extension.reads)
  have idemOver : idem.thenMap (r.thenMap p) = r.thenMap p :=
    congrArg (fun h : Simplicial.Map X X => r.thenMap (h.thenMap p)) split
  let further := pullbackLeftLifts q i extension.kan anodyne q extension.kan
  let swapLifts := liftOfStrictInverse (swapInverse i q) q
  let intoLifts := liftOfStrictInverse extension.onto q
  have embedLifts : Lifts embed q := Lifts.compose intoLifts (Lifts.compose swapLifts further)
  let lifted := embedLifts ⟨idem.thenMap embed, q,
    (congrArg idem.thenMap embedOver).trans ((congrArg (·.thenMap i) idemOver).trans embedOver.symm)⟩
  let iterate := lifted.map
  let chain : Chain := ⟨fun _ => extension.total, fun _ => iterate⟩
  let over : chain.Cocone B := ⟨fun _ => q, fun _ => lifted.readsBottom⟩
  let pulled := pullChain i chain over
  let recover := extension.onto.inv
  have transition (k : Nat) : extension.into.thenMap (pulled.step k) = idem.thenMap extension.into := by
    apply Simplicial.Map.ext
    intro n point
    exact Subtype.ext (Prod.ext
      (congrArg (fun map => map.apply point) (extension.reads.trans
        ((congrArg idem.thenMap extension.reads).trans idemOver).symm))
      (congrArg (fun map => map.apply point) lifted.readsTop))
  let readStage := recover.thenMap r
  have erase (k : Nat) : (pulled.step k).thenMap readStage = readStage := by
    apply Inverse.cancel_left extension.onto
    have read : extension.into.thenMap readStage = r := congrArg (·.thenMap r) extension.onto.forward_inv
    calc
      extension.into.thenMap ((pulled.step k).thenMap readStage) = (idem.thenMap extension.into).thenMap readStage :=
        congrArg (·.thenMap readStage) (transition k)
      _ = idem.thenMap r := congrArg idem.thenMap read
      _ = r := congrArg r.thenMap split
      _ = extension.into.thenMap readStage := read.symm
  let readCone : pulled.Cocone X := ⟨fun _ => readStage, erase⟩
  let nameStage := s.thenMap extension.into
  have nameStep (k : Nat) : nameStage.thenMap (pulled.step k) = nameStage :=
    (congrArg s.thenMap (transition k)).trans (congrArg (fun g => g.thenMap nameStage) split)
  let name := nameStage.thenMap (pulled.inclusion 0)
  have sameName (k : Nat) : nameStage.thenMap (pulled.inclusion k) = name := by
    induction k with
    | zero => rfl
    | succ k previous =>
      exact (congrArg (·.thenMap (pulled.inclusion (k+1))) (nameStep k)).symm.trans
        ((congrArg nameStage.thenMap (pulled.inclusion_step k)).trans previous)
  have stepRead (k : Nat) : readStage.thenMap nameStage = pulled.step k := by
    apply Inverse.cancel_left extension.onto
    exact (congrArg (·.thenMap (r.thenMap nameStage)) extension.onto.forward_inv).trans (transition k).symm
  have fromNamed : name.thenMap readCone.glue = Simplicial.Map.identity X := by
    have stage : nameStage.thenMap readStage = Simplicial.Map.identity X :=
      (congrArg (fun map : Simplicial.Map P P => s.thenMap (map.thenMap r)) extension.onto.forward_inv).trans split
    exact (congrArg nameStage.thenMap (readCone.glue_reads 0)).trans stage
  have toNamed : readCone.glue.thenMap name = Simplicial.Map.identity pulled.colimit := by
    apply pulled.ext
    intro k
    exact (congrArg (·.thenMap name) (readCone.glue_reads k)).trans
      ((congrArg readStage.thenMap (sameName (k+1)).symm).trans
        ((congrArg (·.thenMap (pulled.inclusion (k+1))) (stepRead k)).trans (pulled.inclusion_step k)))
  let introMap := name.thenMap (pullColimit i chain over)
  have namedOver : introMap.thenMap (left i over.glue) = p := by
    have readsColimit : ((pulled.inclusion 0).thenMap (pullColimit i chain over)).thenMap (left i over.glue) = left i q :=
      congrArg (·.thenMap (left i over.glue)) (pullColimit_reads i chain over 0)
    have readsStage : nameStage.thenMap (left i q) = p :=
      (congrArg s.thenMap extension.reads).trans (congrArg (·.thenMap p) split)
    exact (congrArg nameStage.thenMap readsColimit).trans readsStage
  exact ⟨chain.colimit, over.glue, colimitKan chain over (fun _ => extension.kan), introMap,
    composeInverse ⟨readCone.glue, fromNamed, toNamed⟩ (pullColimitInverse i chain over), namedOver⟩

end
end NatCubical.Glue.Sections.SignatureSimplicialTelescopeExtension
