import CubicalGeneratedFormationDescriptors

namespace NatCubical.Glue.Sections.ReflectedTelescope.DependentPiSigma.LexicalRussell.Direct.CutSource.GeneratedFormation.Inventory

open FormationCompiler (Derivation)
open ScheduledRussellProducts (Small)

variable {c : Presheaf.{0}}

/-- The literal primitive payloads in a checked type derivation. Recursive
    product, sum, Path, Glue and pull nodes stay structural. -/
def fields : {c : Presheaf.{0}} → {A : Small c} → Derivation c A → List Payload
  | _, _, .given value => [.given value]
  | _, _, .universeTerm code => [.code code]
  | _, _, .pi head tail | _, _, .sigma head tail => fields head ++ fields tail
  | _, _, .path body line => .path line :: fields body
  | _, _, .glue (input := input) base part extension => .glue input extension :: (fields base ++ fields part)
  | _, _, .pull body change => .pull change :: fields body

theorem certificate_of_fields {A : Small c} (form : Derivation c A) (names : Names)
    (known : ∀ item ∈ fields form, Nonempty (Located names item)) : Nonempty (Certificate names form) := by
  induction form with
  | given value =>
    obtain ⟨located⟩ := known (.given value) (by simp [fields])
    exact ⟨.given located⟩
  | universeTerm code =>
    obtain ⟨located⟩ := known (.code code) (by simp [fields])
    exact ⟨.code located⟩
  | pi first next ihFirst ihNext =>
    obtain ⟨left⟩ := ihFirst (fun item present => known item (by simp [fields, present]))
    obtain ⟨right⟩ := ihNext (fun item present => known item (by simp [fields, present]))
    exact ⟨.pi left right⟩
  | sigma first next ihFirst ihNext =>
    obtain ⟨left⟩ := ihFirst (fun item present => known item (by simp [fields, present]))
    obtain ⟨right⟩ := ihNext (fun item present => known item (by simp [fields, present]))
    exact ⟨.sigma left right⟩
  | path body line ih =>
    obtain ⟨inside⟩ := ih (fun item present => known item (by simp [fields, present]))
    obtain ⟨named⟩ := known (.path line) (by simp [fields])
    exact ⟨.path inside named⟩
  | @glue _ input first next extension ihFirst ihNext =>
    obtain ⟨left⟩ := ihFirst (fun item present => known item (by simp [fields, present]))
    obtain ⟨right⟩ := ihNext (fun item present => known item (by simp [fields, present]))
    obtain ⟨named⟩ := known (.glue input extension) (by simp [fields])
    exact ⟨.glue left right named⟩
  | pull body change ih =>
    obtain ⟨inside⟩ := ih (fun item present => known item (by simp [fields, present]))
    obtain ⟨named⟩ := known (.pull change) (by simp [fields])
    exact ⟨.pull inside named⟩

end NatCubical.Glue.Sections.ReflectedTelescope.DependentPiSigma.LexicalRussell.Direct.CutSource.GeneratedFormation.Inventory
