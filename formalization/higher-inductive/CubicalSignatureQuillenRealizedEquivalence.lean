import CubicalSignatureQuillenDiagonalHomotopy

namespace NatCubical.Glue.Sections.SignatureQuillenDoubleNerve

open PrincipalMatching (SortCategory)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels
open RoofLocalization (Functor Inverse)
open GuardedCarrierReflection (composeInverse)
open GuardedCarrierReflection.MarkedComma
open RoofNerves
open SignatureCocycleNerveInitiality (Contraction)
open SignatureSimplicialRealization (Simplicial Realization Bisimplicial)

universe u v w

variable {A B : SortCategory.{u,u}} (F : Functor A B)

private abbrev Under {p : Nat} (base : Nerve.Simplex B p) := BaseFibre.Under (F := F) (base := base)
private abbrev Over {q : Nat} (source : Nerve.Simplex A q) := overCategory (F.obj (source.obj 0))

private abbrev baseSum (p : Nat) := Simplicial.sum (fun base : Nerve.Simplex B p => Simplicial.nerve (Under F base))
private abbrev sourceSum (q : Nat) := Simplicial.sum (fun source : Nerve.Simplex A q => Simplicial.nerve (Over F source))

private def fromBase {p n : Nat} (x : Resolution F p n) : BaseFibre F x.base n := ⟨x.source, x.route⟩
private def fromSource {q n : Nat} (x : Resolution F n q) : SourceFibre F x.source n := ⟨x.base, x.route⟩

def baseChart (p : Nat) : Simplicial.Map ((double F).row p) (baseSum F p) where
  apply x := ⟨x.base, BaseFibre.toComma (fromBase F x)⟩
  natural a x := congrArg (Sigma.mk x.base) (BaseFibre.to_restrict (fromBase F x) a)

def baseChartBack (p : Nat) : Simplicial.Map (baseSum F p) ((double F).row p) where
  apply x := (BaseFibre.pack (BaseFibre.fromComma x.2)).val
  natural a x := (congrArg (fun fibre => (BaseFibre.pack fibre).val)
    (BaseFibre.from_restrict x.2 a)).trans (BaseFibre.pack_restrict (BaseFibre.fromComma x.2) a)

def sourceChart (q : Nat) : Simplicial.Map ((double F).col q) (sourceSum F q) where
  apply x := ⟨x.source, SourceFibre.toOver (fromSource F x)⟩
  natural a x := congrArg (Sigma.mk x.source) (SourceFibre.to_restrict (fromSource F x) a)

def sourceChartBack (q : Nat) : Simplicial.Map (sourceSum F q) ((double F).col q) where
  apply x := (SourceFibre.pack (SourceFibre.fromOver x.2)).val
  natural a x := (congrArg (fun fibre => (SourceFibre.pack fibre).val)
    (SourceFibre.from_restrict x.2 a)).trans (SourceFibre.pack_restrict (SourceFibre.fromOver x.2) a)

private theorem baseChart_sections (p : Nat) :
    (baseChart F p).thenMap (baseChartBack F p) = Simplicial.Map.identity _ :=
  Simplicial.Map.ext fun x => congrArg (fun fibre => (BaseFibre.pack fibre).val) (BaseFibre.from_to (fromBase F x))

private theorem baseChart_readbacks (p : Nat) :
    (baseChartBack F p).thenMap (baseChart F p) = Simplicial.Map.identity _ :=
  Simplicial.Map.ext fun x => congrArg (Sigma.mk x.1) (BaseFibre.to_from x.2)

private theorem sourceChart_sections (q : Nat) :
    (sourceChart F q).thenMap (sourceChartBack F q) = Simplicial.Map.identity _ :=
  Simplicial.Map.ext fun x => congrArg (fun fibre => (SourceFibre.pack fibre).val) (SourceFibre.from_to (fromSource F x))

private theorem sourceChart_readbacks (q : Nat) :
    (sourceChartBack F q).thenMap (sourceChart F q) = Simplicial.Map.identity _ :=
  Simplicial.Map.ext fun x => congrArg (Sigma.mk x.1) (SourceFibre.to_from x.2)

variable {T : SortCategory.{v,w}} (eval : Realization.{u,v,w} T)

def baseInverse (contracts : ∀ b : B.Obj, Contraction (GuardedCarrierReflection.MarkedComma.category F b)) :
    Inverse (eval.functor.map (baseAugmentation F).diagonal) :=
  eval.rows (baseAugmentation F) (fun p => by
    change Inverse (eval.functor.map ((baseChart F p).thenMap (Simplicial.sumIndex _)))
    exact eval.composed
      (eval.strictInverse (baseChart F p) (baseChartBack F p) (baseChart_sections F p) (baseChart_readbacks F p))
      (eval.contractedSum (fun base : Nerve.Simplex B p => contracts (base.obj (Fin.last p)))))

def sourceInverse : Inverse (eval.functor.map (sourceAugmentation F).diagonal) :=
  eval.columns (sourceAugmentation F) (fun q => by
    change Inverse (eval.functor.map ((sourceChart F q).thenMap (Simplicial.sumIndex _)))
    exact eval.composed
      (eval.strictInverse (sourceChart F q) (sourceChartBack F q) (sourceChart_sections F q) (sourceChart_readbacks F q))
      (eval.contractedSum (fun source : Nerve.Simplex A q => overContraction (F.obj (source.obj 0)))))

/-- Quillen's comparison for a functor with explicitly contracted under
    comma nerves. The inverse uses the two realized augmentations of the
    double nerve, and their relation comes from the original joining arrow. -/
def realizedInverse (contracts : ∀ b : B.Obj, Contraction (GuardedCarrierReflection.MarkedComma.category F b)) :
    Inverse (eval.functor.map (Simplicial.nerveMap F)) := by
  let source := sourceInverse F eval
  let base := baseInverse F eval contracts
  let restore : Inverse source.inv :=
    ⟨eval.functor.map (sourceAugmentation F).diagonal, source.inv_forward, source.forward_inv⟩
  have compare := (eval.homotopy (augmentationHomotopy F)).trans
    (eval.functor.map_comp (sourceAugmentation F).diagonal (Simplicial.nerveMap F))
  have reads : eval.functor.map (Simplicial.nerveMap F) =
      T.thenDo source.inv (eval.functor.map (baseAugmentation F).diagonal) := by
    apply Inverse.cancel_left source
    let b := eval.functor.map (baseAugmentation F).diagonal
    let a := eval.functor.map (sourceAugmentation F).diagonal
    have cancel : T.thenDo (T.thenDo a source.inv) b = b :=
      (congrArg (T.thenDo · b) source.forward_inv).trans (T.id_then b)
    exact compare.symm.trans (cancel.symm.trans (T.assoc a source.inv b))
  exact reads.symm ▸ composeInverse restore base

end NatCubical.Glue.Sections.SignatureQuillenDoubleNerve
