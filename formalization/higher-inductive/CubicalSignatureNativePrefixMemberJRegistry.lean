import CubicalSignatureKaposiKovacsMemberJCatalogue
import CubicalSignatureNativePrefixOccurrenceResolutions

namespace NatCubical.Glue.Sections.SignatureNativePrefixMemberJRegistry

open SignatureIdentityCompiler (Context)
open SignatureKaposiKovacsSyntax (Host Scope RawTerm)
open SignatureKaposiKovacsScopedOccurrences (Address StoredJ readMemberJAt)
open SignatureKaposiKovacsMemberJCatalogue (Entry find find_exact compile available)
open SignatureNativePrefixPaths (Paths)
open SignatureNativePrefixExpressions (Shape Morphism)
open SignatureNativePrefixSharedResolutions (Resolution combine)
open SignatureNativePrefixOccurrenceResolutions (Table)
open PrincipalMatching (SortCategory)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels.RoofLocalization (Functor)

universe u x y

noncomputable section

variable {B : Context.{u}} {C : SortCategory.{x,y}}
  {carrier : Functor C (SignatureNativeDependentSorts.category B)} {P : Paths carrier} {S : Shape P}
  (host : Host.{u}) (scope : Scope.{u}) (root : RawTerm)

abbrev candidates := (compile host scope root).map Entry.address

theorem candidate_exact {address : Address} :
    address ∈ candidates host scope root ↔ ∃ stored, readMemberJAt host scope root address = some stored :=
  List.mem_map.trans (available (host := host) (scope := scope) (root := root))

private theorem read_present {address : Address} (found : address ∈ candidates host scope root) :
    (find host scope root address).isSome := by
  obtain ⟨entry, _, names⟩ := List.mem_map.mp found
  rw [← names, find_exact, entry.replays]
  rfl

/-- Resolve the requested address by the actual typed reader. The
    possible checks are those of one fixed host, root and lexical scope. -/
def entryAt {address : Address} (found : address ∈ candidates host scope root) : Entry host scope root :=
  (find host scope root address).get (read_present host scope root found)

theorem entryAt_exact (entry : Entry host scope root) {address : Address} (same : entry.address = address)
    (found : address ∈ candidates host scope root) : entryAt host scope root found = entry := by
  cases same
  exact Option.get_of_eq_some _
    ((find_exact (host := host) (scope := scope) (root := root) entry.address).trans entry.replays)

variable (interpret : Entry host scope root → Resolution S)

/-- The original rooted syntax supplies the candidates and their exact
    selected checks. The interpreted resolutions form the common table. -/
def table : Table S Address where
  uses := candidates host scope root
  resolve _ found := interpret (entryAt host scope root found)

/-- The resolution stored at an actual checked source address is its
    interpreted resolution with the original whole argument. -/
def select (entry : Entry host scope root) :
    Morphism (combine (table host scope root interpret).entries).arity (interpret entry).arity :=
  let found := List.mem_map_of_mem (f := Entry.address) entry.mem
  let same := congrArg (fun entry => (interpret entry).arity) (entryAt_exact host scope root entry rfl found)
  same ▸ (table host scope root interpret).select found

end
end NatCubical.Glue.Sections.SignatureNativePrefixMemberJRegistry
