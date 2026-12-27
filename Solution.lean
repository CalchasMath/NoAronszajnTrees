module

import NoAronszajn.Conclusion.MainTheorem
public import NoAronszajn.Statement
public import Mathlib.SetTheory.ZFC.Ordinal

/-!
# The theorems with their proofs

These are the same statements as in `Challenge.lean`. Their definitions come from
`NoAronszajn.Statement`, and they are word for word the same as in `Challenge.lean`. The proofs are
the main theorem of the development, `transitiveModel_of_vopenka`, and the weaker
`noAronszajnTrees_of_vopenka`.
-/

public section

set_option autoImplicit false
universe u

/-- If there is a Vopěnka cardinal, then there is a model of ZFC in which no regular cardinal above
ω₁ carries an Aronszajn tree. The model is a set `M` with a binary relation `E`, possibly
ill-founded. -/
theorem noAronszajnTrees {T : Cardinal.{u}} (h : NoAronszajn.IsVopenka T) :
    ∃ (M : Type) (E : M → M → Prop),
      NoAronszajn.ZFC E ∧ NoAronszajn.NoAronszajnTreesAboveOmega1 E :=
  TreeProperty.noAronszajnTrees_of_vopenka h

/-- If there is a Vopěnka cardinal, then there is a countable transitive set `A` such that `A`, with
the membership relation of sets, is a model of ZFC in which no regular cardinal above ω₁ carries an
Aronszajn tree. -/
theorem countableTransitiveModel {T : Cardinal.{u}} (h : NoAronszajn.IsVopenka T) :
    ∃ A : ZFSet.{0}, A.IsTransitive ∧ A.toSet.Countable ∧
      NoAronszajn.ZFC (fun x y : A ↦ x.val ∈ y.val) ∧
      NoAronszajn.NoAronszajnTreesAboveOmega1 (fun x y : A ↦ x.val ∈ y.val) :=
  TreeProperty.transitiveModel_of_vopenka h
