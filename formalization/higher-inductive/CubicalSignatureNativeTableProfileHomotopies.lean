import CubicalSignatureNativePrefixSliceTestHomotopies

namespace NatCubical.Glue.Sections.SignatureNativeTableProfileHomotopies

open BoundSides (CubeSub)
open SignatureIdentityCompiler (Context)
open SignatureNativeArityMotionTables (Tables mapTables)
open SignatureNativePrefixSliceTestHomotopies (tableHomotopy tableHomotopy_end)
open DependentProduct (Section)
open NatCubical.DependentVectors (pathArgument)

universe u

noncomputable section

variable {S T W Q K : Context.{u}} (q : Map Q K) (slot : Map W Q)
  {before : Map S W} {after : Map T W} (hom : RelativeMapHomotopy before after)

/-- A relative homotopy can forget part of its fixed profile without
    changing the underlying whole line or either signed read. -/
def projectHomotopy : RelativeMapHomotopy (before.thenMap slot) (after.thenMap slot) where
  line := hom.line
  lineAt value := (congrArg slot.apply (hom.lineAt value)).trans (slot.natural (before.apply value) CubeSub.weaken).symm
  natural := hom.natural

/-- The table action retains the entire enlarged profile of every
    generalized external slot, beyond its fixed outer parameter. -/
def profileHomotopy : RelativeMapHomotopy
    (mapTables q before (show before.thenMap slot = before.thenMap slot from rfl))
    (mapTables q after (show after.thenMap slot = after.thenMap slot from rfl)) where
  line := (tableHomotopy (projectHomotopy slot hom) q).line
  natural := (tableHomotopy (projectHomotopy slot hom) q).natural
  lineAt {d} table := by
    refine Sigma.ext rfl (heq_of_eq (Section.ext ?_))
    intro e probe key named
    let outer := (CubeSub.weaken : CubeSub d (d+1)).thenDo probe
    let along := pathArgument (probe 0)
    let selected := table.2.apply outer key (named.trans (K.compose table.1 CubeSub.weaken probe))
    change after.apply (T.restrict (hom.line selected) along) = before.apply selected
    exact (after.natural (hom.line selected) along).symm.trans
      ((congrArg (fun point => W.restrict point along) (hom.lineAt selected)).trans
        ((W.compose (before.apply selected) CubeSub.weaken along).trans (W.identity _)))

/-- The chosen table path has the actual postcomposition of each signed
    original section, with no cast on its external probe. -/
theorem profileHomotopy_end (side : Bool) :
    ((profileHomotopy q slot hom).atEnd side).value =
      mapTables q (hom.atEnd side).value
        (show (hom.atEnd side).value.thenMap (after.thenMap slot) = before.thenMap slot from
          Map.equal_of_apply_eq fun point => congrArg slot.apply ((hom.atEnd side).over point)) :=
  tableHomotopy_end (projectHomotopy slot hom) q side

end
end NatCubical.Glue.Sections.SignatureNativeTableProfileHomotopies
