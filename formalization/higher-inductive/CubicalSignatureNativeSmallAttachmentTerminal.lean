import CubicalSignatureNativeSmallAttachmentModels
import CubicalSignatureNativePrefixUniverseTerminal

namespace NatCubical.Glue.Sections.SignatureNativeSmallAttachmentTerminal

open SignatureIdentityCompiler (Context)
open SignatureNativeMixedPrefixes (Prefix)
open SignatureNativePrefixExpressions (Shape)
open SignatureNativeSmallAttachmentModels (Attachment Model Arrow)
open SignatureNativePrefixUniverseTerminal (terminalAt)
open SignatureNativePointedRoofs (unit)
open BoundSides (CubeSub)

universe u

noncomputable section

variable {K : Context.{u}} {P : Prefix K} {arity : Shape P.paths} (attached : Attachment arity)

/-- The unit display at the actual earlier terminal has a unique name
    for the whole attachment. -/
def model : Model attached where
  display := terminalAt arity P.terminal.obj
  name := ⟨(attached.project P.terminal.obj).thenMap (unit (arity.space P.terminal.obj)).point, fun _ => rfl⟩

theorem project_injective (d : Nat) : Function.Injective (@(model attached).project.apply d) :=
  fun _ _ same => Sigma.ext same (heq_of_eq (Subsingleton.elim (α := PUnit.{u+1}) _ _))

variable (source : Model attached)

private abbrev underlying := SignatureNativePrefixUniverseTerminal.arrow arity source.display (P.terminal.arrow source.old)

/-- The unique underlying display map preserves the attachment name
    since both named values lie in the same unit fibre. -/
def arrow : Arrow source (model attached) where
  display := underlying attached source
  reads := Map.equal_of_apply_eq fun point => project_injective attached _
    (((underlying attached source).value.over (source.name.value.apply point)).trans
      ((congrArg (arity.change (P.terminal.arrow source.old)).apply (source.name.over point)).trans
        (((model attached).name.over ((attached.map (P.terminal.arrow source.old)).value.apply point)).trans
          ((attached.map (P.terminal.arrow source.old)).over point)).symm))

theorem unique (candidate : Arrow source (model attached)) : candidate = arrow attached source :=
  Arrow.ext (P.terminal.unique candidate.old)
    (congrArg (fun f => f.value.value)
      (SignatureNativePrefixUniverseTerminal.arrow_unique arity source.display (P.terminal.arrow source.old)
        candidate.display (P.terminal.unique candidate.old)))

/-- The actual unique terminal arrow preserves the chosen Kan operations. -/
theorem preserves : (arrow attached source).display.value.Preserves source.family.kan (model attached).family.kan := by
  intro d box allowed
  let move := (arrow attached source).display.value
  apply project_injective attached d
  exact (move.over (source.family.kan.compose box allowed)).trans
    ((congrArg (arity.change (P.terminal.arrow source.old)).apply (source.family.kan.atUpper box allowed)).trans
      (((arity.change (P.terminal.arrow source.old)).natural box.parameter (CubeSub.close true)).symm.trans
        ((model attached).family.kan.atUpper (move.mapBox box) allowed).symm))

abbrev matching :=
  SignatureNativePrefixUniverseTerminal.matchingKan arity source.display (P.terminal.arrow source.old)

end
end NatCubical.Glue.Sections.SignatureNativeSmallAttachmentTerminal
