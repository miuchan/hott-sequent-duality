import CubicalSignatureNativeSmallAttachmentCandidateBaseChange
import CubicalSignatureNativePrefixUniverseShapes
import CubicalSignatureNativePrefixUniverseTerminal
import CubicalSignatureNativeCodeLineInitiality

namespace NatCubical.Glue.Sections.SignatureNativeVariableArityCellInitiality

open SignatureIdentityCompiler (Context)
open SignatureNativeMixedPrefixes (Prefix)
open SignatureNativePrefixExpressions (Shape indices totals)
open SignatureNativePrefixUniverseShapes (declaredTotal)
open SignatureNativePrefixUniverseTerminal (terminalAt)
open SignatureNativePrefixUniverseMatchingComposition (totalKan)
open SignatureNativeSmallAttachmentProducts (attachment small)
open SignatureNativeSmallAttachmentCompletion (candidate)
open SignatureNativeSmallAttachmentHomotopy (Localized)
open SignatureNativeSmallAttachmentCandidateBaseChange (localizedInitial_product)
open SignatureNativeFullGuardedJSmallness (displayedSmall)
open SignatureNativeRelativeKanSmallness (Small)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels
open GuardedDerivedInitiality (Initial)
open GuardedCarrierReflection

universe u
noncomputable section

variable {B : Context.{u}} (P : Prefix B)

def indexKan {X Y : P.models.Obj} (f : P.models.Hom X Y) (marked : P.Marked f) :
    Kan Cofibrations.original ((indices P.paths).change f) :=
  (Classical.choice (P.coreMarked marked).1).kan

def carrierKan {X Y : P.models.Obj} (f : P.models.Hom X Y) (marked : P.Marked f) :
    Kan Cofibrations.original ((totals P.paths).change f) :=
  (Classical.choice (SignatureNativeDependentSorts.Marked.total (P.coreMarked marked))).kan

variable (smallBase : Small.{u} B) {cell : Context.{u}} (smallCell : Small.{u} cell)

abbrev indexSmall (X : P.models.Obj) : Small.{u} ((indices P.paths).space X) :=
  displayedSmall (P.carrier.obj X).index.family smallBase

abbrev totalSmall (X : P.models.Obj) : Small.{u} ((totals P.paths).space X) :=
  displayedSmall (P.carrier.obj X).total.family smallBase

variable {start : P.models.Obj} (initial : Initial (D := Localization.category (D := P.models) P.Marked) start)

/-- A fixed cell can be attached at every actual parameter of the
    old native index, including when that index changes with the model. -/
def overIndices :
    Initial (D := Localized (attachment (indices P.paths) cell))
      (candidate (indexSmall P smallBase) (small (indices P.paths) cell (indexSmall P smallBase start) smallCell)) :=
  localizedInitial_product (indices P.paths) cell (indexSmall P smallBase) smallCell initial (indexKan P)

/-- The corresponding attachment over the varying native total sort. -/
def overTotals :
    Initial (D := Localized (attachment (totals P.paths) cell))
      (candidate (totalSmall P smallBase) (small (totals P.paths) cell (totalSmall P smallBase start) smallCell)) :=
  localizedInitial_product (totals P.paths) cell (totalSmall P smallBase) smallCell initial (carrierKan P)

section Declared

private abbrev original := totals P.paths
abbrev withUniverse := P.adjoinUniverse (original P)
abbrev newTotal : Shape (withUniverse P).paths := declaredTotal (original P)

def declaredKan {X Y : (withUniverse P).models.Obj} (f : (withUniverse P).models.Hom X Y)
    (marked : (withUniverse P).Marked f) : Kan Cofibrations.original ((newTotal P).change f) :=
  totalKan f (carrierKan P f.old marked.1) (Classical.choice marked.2).kan

abbrev declaredSmall (X : (withUniverse P).models.Obj) : Small.{u} ((newTotal P).space X) :=
  displayedSmall X.family.family (totalSmall P smallBase X.old)

/-- The selected universe itself can supply the varying arity of the
    next free attachment. Its new relative mark and the earlier
    carrier mark give the chosen Kan arity change. -/
def overDeclaredTotal {start : (withUniverse P).models.Obj}
    (initial : Initial (D := Localization.category (D := (withUniverse P).models) (withUniverse P).Marked) start) :
    Initial (D := Localized (attachment (newTotal P) cell))
      (candidate (declaredSmall P smallBase) (small (newTotal P) cell (declaredSmall P smallBase start) smallCell)) :=
  localizedInitial_product (newTotal P) cell (declaredSmall P smallBase) smallCell initial (declaredKan P)

/-- Over an inhabited old parameter the fresh arity distinguishes
    the original empty and unit choices at the actual universe. -/
theorem declared_total_varies {X : P.models.Obj} {d : Nat} (point : ((original P).space X).At d) :
    ∃ first next : (withUniverse P).models.Obj, first.old = next.old ∧
      (¬ Nonempty (((newTotal P).space first).At d)) ∧ Nonempty (((newTotal P).space next).At d) := by
  let first : (withUniverse P).models.Obj :=
    ⟨X, SignatureNativeCodeLineInitiality.emptyFamily ((original P).space X)⟩
  let next := terminalAt (original P) X
  exact ⟨first, next, rfl, fun ⟨value⟩ => value.2.elim, ⟨⟨point, PUnit.unit⟩⟩⟩

end Declared

end
end NatCubical.Glue.Sections.SignatureNativeVariableArityCellInitiality
