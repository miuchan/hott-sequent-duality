import CubicalLexicalDirectOrdinaryRootJoins
import CubicalLexicalDirectPathRootPeaks
import CubicalLexicalDirectPrincipalOverlaps

namespace NatCubical.Glue.Sections.ReflectedTelescope.DependentPiSigma.LexicalRussell.Direct.CutSource

open SimpleFunctions (ReductionJoin)

abbrev canonicalSourceRules (host : Host) : RootRelation := canonicalOrdinaryRules host writtenFormationRank

variable {context : Presheaf.{0}} {scope : Telescope context count} {decls : VariableDeclarations scope}

theorem canonicalSourceRules_includesPrincipal (host : Host) : IncludesPrincipal (canonicalSourceRules host) host :=
  fun step => .inl (.inl (.inl (withEndpointRepair_includesPrincipal host step)))

theorem canonicalSourceRules_excludesIntro (host : Host) : ExcludesPrincipalIntro (canonicalSourceRules host) := by
  intro _ _ _ _ _ _ edge shell
  rcases edge with ((prior | erase) | annotate) | script
  · exact withEndpointRepair_excludesIntro host prior shell
  · cases erase
    exact shell
  · cases annotate
    exact shell
  · cases script
    exact shell

private theorem ContextStep.intoCanonicalSource {host : Host} {before after : CutSource scope decls}
    (step : ContextStep (withAscriptionAliases (withEndpointRepair host) host writtenFormationRank) before after) :
    ContextStep (canonicalSourceRules host) before after := by
  induction step with
  | root move =>
    rcases move with previous | alias
    · exact .root (.inl (.inl (.inl previous)))
    · exact .root (.inl (.inr alias))
  | ascribeBuilt type _ ih => exact .ascribeBuilt type ih
  | ascribeBuiltCode code _ ih => exact .ascribeBuiltCode code ih
  | cut ctx _ ih => exact .cut ctx ih
  | lambda head _ ih => exact .lambda head ih
  | applyFn arg _ ih => exact .applyFn arg ih
  | applyArg fn _ ih => exact .applyArg fn ih
  | pairLeft head tail right _ ih => exact .pairLeft head tail right ih
  | pairRight head tail left _ ih => exact .pairRight head tail left ih
  | first _ ih => exact .first ih
  | second _ ih => exact .second ih
  | pathAbstract _ ih => exact .pathAbstract ih
  | pathLower family upper body _ ih => exact .pathLower family upper body ih
  | pathUpper family lower body _ ih => exact .pathUpper family lower body ih
  | pathBody family lower upper _ ih => exact .pathBody family lower upper ih
  | pathApply position _ ih => exact .pathApply position ih
  | glueBase formed part _ ih => exact .glueBase formed part ih
  | gluePart formed base _ ih => exact .gluePart formed base ih
  | unglue _ ih => exact .unglue ih
  | composeCap family guards walls _ ih => exact .composeCap family guards walls ih
  | composeWall family cap guards index _ others ih => exact .composeWall family cap guards index ih others

/-- The original principal rules commute with proper contextual
steps in the same relation that also normalizes ascriptions and
ordinary beta scripts. -/
theorem PrincipalRoot.canonicalSource_inner_join {host : Host} {source left right : CutSource scope decls}
    (principal : PrincipalRoot host source left) (competing : ContextStep (canonicalSourceRules host) source right) :
    (canonicalSourceRules host).moves source right ∨ ReductionJoin (ContextStep (canonicalSourceRules host)) left right :=
  principal.inner_join_for (canonicalOrdinaryRules_sound host writtenFormationRank)
    (canonicalSourceRules_includesPrincipal host) (canonicalSourceRules_excludesIntro host) competing

/-- The two shapes of original principal root pairs for which the
general theorem still needs a separate comparison. -/
def PrincipalRootComparisonPending (source left right : CutSource scope decls) : Prop :=
  match source with
  | .compose _ _ _ _ => True
  | .pathApply (.pathAt _ lower upper _) position => OppositeEndpointPeak scope position lower upper left right
  | _ => False

private theorem writtenRanks_separate (left right : CutSource scope decls) :
    AnnotationKeysSeparate writtenFormationRank left right := by
  cases left
  case ascribeBuilt =>
    cases right <;> first | exact True.intro | exact writtenFormationRank_inj
  all_goals exact True.intro

/-- Original root/root peaks join in one common reduction system,
with explicit residual cases for full-wall computations
and opposing declared endpoint conditions. -/
theorem PrincipalRoot.canonicalSource_sameRoot_cases
    {host : Host} {source left right : CutSource scope decls}
    (first : PrincipalRoot host source left) (next : PrincipalRoot host source right) :
    ReductionJoin (ContextStep (canonicalSourceRules host)) left right ∨
      PrincipalRootComparisonPending source left right := by
  by_cases ordinary : OrdinaryRootSource source
  · exact .inl (PrincipalRoot.ordinary_join writtenFormationRank ordinary first next (writtenRanks_separate left right))
  cases first with
  | path checked position =>
    exact .inl ((principal_computedPath_root_peak (.path checked position) next).map id
      (fun move => move.intoCanonicalSource))
  | declaredPath family low high body condition position =>
    rcases principal_declaredPath_root_peak_cases (.declaredPath family low high body condition position) next
      with joined | opposite
    · exact .inl (joined.map id (fun move => move.intoCanonicalSource))
    · exact .inr opposite
  | endpoint family low high body condition position side atEnd endpoint =>
    rcases principal_declaredPath_root_peak_cases
      (.endpoint family low high body condition position side atEnd endpoint) next with joined | opposite
    · exact .inl (joined.map id (fun move => move.intoCanonicalSource))
    · exact .inr opposite
  | kanFull => exact .inr True.intro
  | _ => exact (ordinary True.intro).elim

end NatCubical.Glue.Sections.ReflectedTelescope.DependentPiSigma.LexicalRussell.Direct.CutSource
