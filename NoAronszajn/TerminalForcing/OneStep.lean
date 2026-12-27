module

public import NoAronszajn.BooleanExtensions.Amalgams
public import NoAronszajn.BooleanExtensions.ProductsOfAmalgams

/-!
# One step: a normal fine measure with values in the algebra constructed so far

Let X be the algebra which a run has reached. The next algebra Y is already known: it is the product
of amalgams from TerminalForcing/Candidates. What is missing is the connection between the two, a
homomorphism F from Y back to X. We want F to be onto, to be the identity on the base, to respect
the labels, to preserve joins of fewer than κ elements, and to satisfy

F (⨆ h, e h ⊓ g h) = ⨆ h, F (g h)

for all functions g from H to Y. Here κ is the cardinal at which the run takes place (it was called
c in the last chapters), and e h is the Boolean value of the statement that h belongs to the small
subset s of H which is given by a coordinate of the product. This equation defines
`StageMaps.IsFineNormal`.

The reader should think of F as a measure. If X had only two elements, then F would be a κ-complete
ultrafilter on the algebra Y, and the equation would say that this ultrafilter is fine and normal.
In general F is an X-name for such an ultrafilter. We know how to obtain measures from elementary
embeddings. If j has critical point κ, then a set belongs to the measure if its image under j
contains the seed, and for a normal fine measure on P_κ(H) the seed is the pointwise image j[H].
This works because there is one point at which everything is evaluated. In our situation the seed
would be a coordinate of a larger product Q, the image of Y under j, at which s = j[H] and at which
we find an extension of X. And here is the difficulty. Density gives us, for each nonzero x in X, a
condition which extends X below x. For two different elements x these conditions may have different
algebras and different lengths, and in general they have no common extension.

**The idea.** This does no harm. Fix x, and consider the coordinate of Q which belongs to it. There
both X and Y are mapped to one and the same algebra D, and they agree on the base. Since D adds no
new subsets of sets of the relevant size to V^X, there is a nonzero d in D below which every element
y of Y agrees with an element of X. So we can read off the value of F at y, at least locally, namely
on the projection of d to X. The value is forced upon us; no choice is involved. It turns out that
these projections are dense in X. So we take a maximal antichain of X below them, and we let F y be
the element of X which has the right value on each member of the antichain. We never need a common
extension of the algebras D.

One requirement does not come for free: F has to be onto. This is what the tables in the definition
of the product are good for. Since X is centered over the base B by at most #H filters, each x in X
has a code, which is a function from H to B. We choose the coordinate of Q such that its table
contains the codes of all elements of X. Then the element of Y which the tables assign to the code
of x is mapped to x.

The theorem at which we arrive is `OneStep.exists_step`. Under suitable assumptions on the
cardinals, on the base and on the amalgams, there is a step from X to Y as soon as X and Y can be
compared below every nonzero x in X; this means that both are mapped to an algebra D as above. Where
do such comparisons come from? We need a map from Y to a larger product Q, and some factor of Q has
to contain an extension of X below x. The first of these is the subject of
TerminalForcing/ActionOfAnEmbedding, the second one of TerminalForcing/PlacesForRuns.

## Main definitions

* `OneStep.Comparison`: an algebra D in which X and Y can be compared below x.
* `OneStep.AreCodes`: functions from H to B which decide whether two elements of X are equal.

## Main results

* `OneStep.exists_normal_measure`: let every element of Y be a mixture of elements of a family
  indexed by I. If X and Y can be compared below every nonzero x, then there is a homomorphism F
  from Y to X which is fine and normal and has the other required properties, except that it might
  not be onto.
* `OneStep.exists_codes`: codes for the elements of an algebra which is centered over B by at most
  |H| filters.
* `OneStep.decode_code`: every element of X is recovered from its code by means of the table. This
  makes F onto.
* `OneStep.exists_step`: the step, from comparisons below every nonzero x.
-/

@[expose] public section

open Cardinal Set
open scoped Classical
universe u
noncomputable section

namespace TreeProperty.OneStep
open StageMaps InverseLimits

/-! ### Reading Y in X, locally

Let X and Y be algebras over B which are both mapped to an algebra C, such that the two
homomorphisms agree on B. Every element of Y is a mixture, with coefficients in B, of elements f t
which are indexed by some set I. Suppose that V^C has no subsets of I which are not in V^X. Then
there is a nonzero d in C such that each f t agrees below d with an element of X. But then this is
true for all elements of Y, since the coefficients of the mixtures belong to both algebras.
-/

section
variable {X B Y C I : Type u} [CompleteBooleanAlgebra X] [CompleteBooleanAlgebra B]
    [CompleteBooleanAlgebra Y] [CompleteBooleanAlgebra C] {k : CompleteLatticeHom B X}
    {l : CompleteLatticeHom B Y} {i : CompleteLatticeHom X C} {j : BoundedLatticeHom Y C}
    {f : I → Y}

/-- Let C be non-trivial, and let the elements f t represent all elements of Y. If X → C adds no new
subsets of the index set I, then there is a nonzero d in C below which every element of Y agrees
with an element of X. -/
theorem exists_reading [Nontrivial C] (h : Represents l f) (sq : ∀ b, j (l b) = i (k b))
    (r : AddsNoSubsets i I) : ∃ d : C, d ≠ ⊥ ∧ ∀ y : Y, ∃ x : X, d ⊓ j y = d ⊓ i x := by
  obtain ⟨d, _, n, g, on⟩ := r (fun t ↦ j (f t)) ⊤ top_ne_bot
  refine ⟨d, n, fun y ↦ ?_⟩
  -- An element y is the mixture of the f t, with coefficients e t. So it agrees below d with the
  -- mixture of the g t with the same coefficients.
  let e (t : I) := eqValue l y (f t)
  have cover : (⨆ t, i (k (e t))) = ⊤ := by
    simpa only [map_iSup, map_top] using congrArg (fun b ↦ i (k b)) (h y)
  refine ⟨⨆ t, k (e t) ⊓ g t, ?_⟩
  calc
    d ⊓ j y = (⨆ t, i (k (e t))) ⊓ (d ⊓ j y) := by rw [cover, top_inf_eq]
    _ = d ⊓ i (⨆ t, k (e t) ⊓ g t) := by
      simp only [map_iSup, map_inf, iSup_inf_eq, inf_iSup_eq]
      refine iSup_congr fun t ↦ ?_
      have a := congrArg j (eqValue_inf l y (f t))
      rw [map_inf, map_inf, sq] at a
      rw [inf_left_comm, a, inf_left_comm, on, inf_left_comm]

/-- If two elements of X have the same image below d, then they agree below the projection of d. -/
theorem projection_inf_eq {d : C} {x y : X} (h : d ⊓ i x = d ⊓ i y) :
    projection i d ⊓ x = projection i d ⊓ y :=
  le_antisymm (le_inf inf_le_left (projection_inf _ (h.le.trans inf_le_right)))
    (le_inf inf_le_left (projection_inf _ (h.ge.trans inf_le_right)))

end

/-! ### Comparing X and Y below the elements of X

A `Comparison` below x is an algebra D in which X and Y can be compared, where x is sent to 1. By
the last section there is a nonzero d in D below which all elements of Y agree with elements of X.
We make this choice for every nonzero x. The projections of the elements d to X are dense, because
the one which belongs to x lies below x. Hence there is a maximal antichain of X consisting of
elements below such projections. On each member of the antichain the comparison tells us the value
of F at y, and we put these values together. The algebras D which belong to different members of the
antichain have nothing to do with each other.
-/

section
variable {X B Y H I Z : Type u} [CompleteBooleanAlgebra X] [CompleteBooleanAlgebra B]
    [CompleteBooleanAlgebra Y] {κ ξ : Cardinal.{u}} {k : CompleteLatticeHom B X}
    {l : CompleteLatticeHom B Y} {f : I → Y}
variable {e : H → Y} {v : Z → Y} {w : Z → X}

/-- A comparison of X and Y below x, where X and Y are algebras over B. The family e in Y will be
used for the diagonal union, and the elements v z of Y are supposed to correspond to the elements w
z of X. -/
structure Comparison (κ : Cardinal.{u}) (k : CompleteLatticeHom B X) (l : CompleteLatticeHom B Y)
    (e : H → Y) (v : Z → Y) (w : Z → X) (ξ : Cardinal.{u}) (x : X) where
  /-- The algebra in which X and Y are compared. -/
  D : Type u
  [alg : CompleteBooleanAlgebra D]
  [proper : Nontrivial D]
  /-- The complete homomorphism from X. -/
  left : CompleteLatticeHom X D
  /-- The homomorphism from Y. -/
  right : BoundedLatticeHom Y D
  /-- The element x is sent to 1. -/
  hit : left x = ⊤
  /-- No new subsets of ξ are added to V^X. -/
  reads : AddsNoSubsets left (Idx ξ)
  /-- Joins of fewer than κ elements of Y are preserved. -/
  short : PreservesSmallJoins κ right
  /-- The two homomorphisms agree on B. -/
  base : ∀ b, right (l b) = left (k b)
  /-- Corresponding elements of X and Y have the same image. -/
  agree : ∀ z, right (v z) = left (w z)
  /-- The diagonal union of g is sent to the join of the images of all g h. (In particular, every e
  h is sent to 1.) -/
  diagonal : ∀ g : H → Y, right (⨆ h, e h ⊓ g h) = ⨆ h, right (g h)

attribute [instance] Comparison.alg Comparison.proper

/-- Suppose that every element of Y is a mixture of at most ξ given elements, and that X and Y can
be compared below every nonzero x in X. Then there is a homomorphism F from Y to X which preserves
joins of fewer than κ elements, is fine and normal for the family e, is the identity on B, and sends
v z to w z. -/
theorem exists_normal_measure (few : #I ≤ ξ) (lab : Represents l f)
    (comparisons : ∀ x : X, x ≠ ⊥ → Nonempty (Comparison κ k l e v w ξ x)) :
    ∃ F : BoundedLatticeHom Y X, PreservesSmallJoins κ F ∧ IsFineNormal F e ∧
      (∀ b, F (l b) = k b) ∧ ∀ z, F (v z) = w z := by
  -- For each nonzero x we choose a comparison and a nonzero d x below which every element y of Y
  -- agrees with an element g x y of X.
  let c (x : Posets.NonzeroElement X) := Classical.choice (comparisons _ x.property)
  choose d nd g hg using fun x : Posets.NonzeroElement X ↦
    exists_reading lab (c x).base ((c x).reads.of_card_le few)
  -- Let U x be the projection of d x to X. It lies below x. So the elements U x are dense in
  -- X, and their join is 1.
  let U (x : Posets.NonzeroElement X) := projection (c x).left (d x)
  have full : (⨆ x, U x) = ⊤ := by
    by_contra no
    have nz : (⨆ x, U x)ᶜ ≠ ⊥ := by simpa using no
    let x : Posets.NonzeroElement X := ⟨_, nz⟩
    have h : U x ≤ (⨆ y, U y)ᶜ := (projection_le_iff _ _ _).mpr (le_top.trans_eq (c x).hit.symm)
    exact projection_ne_bot _ (nd x)
      (bot_unique ((le_inf (le_iSup U x) h).trans inf_compl_eq_bot.le))
  -- We refine them to pairwise disjoint elements p x with join 1.
  obtain ⟨p, sub, cov, split⟩ := exists_disjoint_refinement U
  rw [full] at cov
  let D (a : Posets.NonzeroElement X) := (c a).left (p a) ⊓ d a
  -- Claim. Elements of X are determined by their images below the elements D a. For on each p a
  -- this is true, because p a lies below a projection.
  have detect (u u' : X)
      (h : ∀ a, D a ⊓ (c a).left u = D a ⊓ (c a).left u') : u = u' := by
    have same (a) : p a ⊓ u = p a ⊓ u' := by
      have s : U a ⊓ (p a ⊓ u) = U a ⊓ (p a ⊓ u') := by
        refine projection_inf_eq ?_
        rw [map_inf, map_inf, ← inf_assoc, ← inf_assoc, inf_comm (d _)]
        exact h a
      rwa [← inf_assoc, ← inf_assoc, inf_eq_right.mpr (sub a)] at s
    rw [← top_inf_eq u, ← top_inf_eq u', ← cov, iSup_inf_eq, iSup_inf_eq]
    exact iSup_congr same
  -- Let F y be the mixture of the values of y on the elements p a. All identities for F can be
  -- checked below the elements D a.
  let F₀ (y : Y) := ⨆ a, p a ⊓ g a y
  have read (y a) : D a ⊓ (c a).left (F₀ y) = D a ⊓ (c a).right y := by
    have same : p a ⊓ F₀ y = p a ⊓ g a y := by
      refine le_antisymm ?_ (le_inf inf_le_left (le_iSup (fun t ↦ p t ⊓ g t y) a))
      rw [inf_iSup_eq]
      refine iSup_le fun b ↦ ?_
      by_cases h : a = b
      · subst b; exact inf_le_right
      rw [← inf_assoc, split a b h, bot_inf_eq]
      exact bot_le
    unfold D
    rw [inf_assoc _ _ ((c _).right y), hg, inf_right_comm, ← map_inf, same, map_inf]
    ac_rfl
  let F : BoundedLatticeHom Y X := {
    toFun := F₀
    map_top' := detect _ _ fun a ↦ by rw [read, map_top, map_top]
    map_bot' := detect _ _ fun a ↦ by rw [read, map_bot, map_bot]
    map_sup' := fun x y ↦ detect _ _ fun a ↦ by
      rw [read, map_sup, map_sup, inf_sup_left, inf_sup_left, read, read]
    map_inf' := fun x y ↦ detect _ _ fun a ↦ by
      rw [read, map_inf, map_inf, ← inf_assoc, ← read, inf_assoc, inf_left_comm, ← read,
        inf_left_comm] }
  refine ⟨F, fun J s r ↦ detect _ _ fun a ↦ ?_, fun r ↦ detect _ _ fun a ↦ ?_,
    fun b ↦ detect _ _ fun a ↦ by rw [show F _ = F₀ _ from rfl, read, (c _).base],
    fun z ↦ detect _ _ fun a ↦ by rw [show F _ = F₀ _ from rfl, read, (c _).agree]⟩
  · rw [show F _ = F₀ _ from rfl, read, (c _).short J s, map_iSup, inf_iSup_eq, inf_iSup_eq]
    exact iSup_congr fun t ↦ (read _ _).symm
  · rw [show F _ = F₀ _ from rfl, read, (c _).diagonal, map_iSup, inf_iSup_eq, inf_iSup_eq]
    exact iSup_congr fun t ↦ (read _ _).symm

end

/-! ### Codes and tables

We turn to the question why F is onto. Let X be centered over B by at most |H| filters. We code an
element x of X by a function c x from H to B: it consists of the values of "x belongs to F_t", for
all filters F_t, where the remaining places are filled with 0. Two elements of X are equal in the
quotient X/B, as far as a given b in B is concerned, if and only if their codes agree on b.

A table t at a coordinate (y,s,t) is a set of pairs of an element and a function on s, and so it may
contain all pairs of x and its code at the same time. Suppose that we have such a table. To a
function c the table assigns the join of all x, each of them multiplied with the Boolean value of
the statement that c agrees with the code of x. If c is the code of some x, then this join is x
itself.
-/

section
variable {X B C H T : Type u} [CompleteBooleanAlgebra X] [CompleteBooleanAlgebra B]
    [CompleteBooleanAlgebra C] {k : CompleteLatticeHom B X}

/-- Say that the functions c x are codes for the elements x of X if and only if, for all x and y,
the value of x = y in the quotient X/B is the value of the statement that c x and c y are equal. -/
def AreCodes (k : CompleteLatticeHom B X) (c : X → H → B) :=
  ∀ x y, eqValue k x y = ⨅ h, bihimp (c x h) (c y h)

/-- If X is centered over B by at most |H| filters, then its elements have codes. -/
theorem exists_codes {X : StageSystem.Stage B} (h : HasFewFilters H X) :
    ∃ c : X.C → H → B, AreCodes X.K c := by
  obtain ⟨T, F, ⟨g⟩, e⟩ := h
  -- We transfer the values at the filters to H along an injection g from T to H.
  let c (x : X.C) := Function.extend g (fun t ↦ F.filterValue t x) fun _ ↦ ⊥
  have same (x t) : c x (g t) = F.filterValue t x := g.injective.extend_apply _ _ t
  refine ⟨c, fun x y ↦ eq_of_forall_le_iff fun b ↦ ?_⟩
  rw [le_eqValue_iff, le_iInf_iff, ← e]
  -- Two elements are equal on b if and only if all their values at the filters are equal on b.
  refine ⟨fun e u ↦ BV.imp_eq.mpr ?_, fun z ↦ ?_⟩
  · by_cases w : ∃ t, g t = u
    · obtain ⟨t, rfl⟩ := w
      rw [same, same, ← F.cut, ← F.cut, e]
    · rw [show c x u = ⊥ from Function.extend_apply' _ _ _ w,
        show c y u = ⊥ from Function.extend_apply' _ _ _ w]
  · have eq (t : T) : F.filterValue t (F.hom b ⊓ x) = F.filterValue t (F.hom b ⊓ y) := by
      rw [F.cut, F.cut, ← same, ← same]
      exact BV.imp_eq.mp (z (g t))
    exact le_antisymm (F.le_of_filterValue_le fun t ↦ (eq t).le)
      (F.le_of_filterValue_le fun t ↦ (eq t).ge)

variable {B' : Type u} [CompleteBooleanAlgebra B'] {a : Arm B'} {s : a.Sheet T} {c : X → H → B}
    {i : CompleteLatticeHom X C} {up : CompleteLatticeHom B a.V} {own : CompleteLatticeHom X a.Q}
    {out : CompleteLatticeHom a.D C}

/-- Suppose that the codes have the same images in C on both sides, as in `rows` and `cols`, and
that the table contains every element of X with its code. Then the table assigns to the code of x
the element x itself, in the algebra C. -/
theorem decode_code (t : H ≃ s.trace) {g : X → T → B'} (code : AreCodes k c)
    (rows : ∀ x h, out (a.L (g x (t h).val)) = i (k (c x h)))
    (cols : ∀ u, out (a.L (a.β (up u))) = i (k u)) (data : ∀ x, out (a.J (own x)) = i x)
    (tab : s.table = range fun x ↦ (own x, fun h ↦ up (c x (t.symm h)))) (x : X) :
    out (s.decode (g x)) = i x := by
  -- Computed in C, the Boolean value of the statement that the code of x agrees with the code of y
  -- is the Boolean value of x = y.
  have mask (y : X) : out (a.L (⨅ h : s.trace, bihimp (g x h) (a.β (up (c y (t.symm h)))))) =
      i (k (eqValue k x y)) := by
    rw [code x y, ← t.iInf_comp]
    simp only [map_iInf, map_bihimp, rows, cols, Equiv.symm_apply_apply]
  rw [Arm.Sheet.decode, map_iSup]
  refine le_antisymm (iSup_le fun z ↦ ?_) ?_
  -- A pair in the table belongs to some y. It contributes the image of y, multiplied with the
  -- Boolean value of x = y, and this lies below the image of x.
  · obtain ⟨z, h⟩ := z
    rw [tab] at h
    obtain ⟨y, rfl⟩ := h
    change out (a.L (⨅ h : s.trace, bihimp (g x h) (a.β (up (c y (t.symm h))))) ⊓ a.J (own y)) ≤ _
    rw [map_inf, mask, data, ← map_inf]
    exact OrderHomClass.mono i ((eqValue_inf k x y).ge.trans inf_le_right)
  -- The pair which belongs to x contributes all of x.
  · refine le_iSup_of_le ⟨(own x, fun h ↦ up (c x (t.symm h))), tab.ge ⟨x, rfl⟩⟩ ?_
    change i x ≤ out (a.L (⨅ h : s.trace, bihimp (g x h) (a.β (up (c x (t.symm h))))) ⊓ a.J (own x))
    have h : eqValue k x x = ⊤ := top_unique (le_eqValue_iff.mpr rfl)
    rw [map_inf, mask, data, h, map_top, map_top, top_inf_eq]

end

/-! ### The step

Putting the pieces together is routine. The comparisons give the measure F, and F is onto because
every element of X has been recovered from its code.
-/

/-- Let |H| be infinite, and suppose that in V^B a set of size at most |H| has at most ξ subsets.
Let X be an algebra over B which is centered over B by at most |H| filters. Consider a product with
at most |H| coordinates, for small old conditions A y. Suppose that for every coding of X and every
nonzero x in X there is a comparison of X with the product below x for which the elements which the
tables assign to the codes correspond to the elements of X, and the elements v z to the elements w
z. Then there is a homomorphism F from the product onto X which preserves joins of fewer than κ
elements, is fine and normal, is the identity on B, and sends v z to w z. -/
theorem exists_step {B Y H Z : Type u} [CompleteBooleanAlgebra B] {κ ξ : Cardinal.{u}}
    {A : Y → Arm B} {X : StageSystem.Stage B} {v : Z → Arm.Product A H}
    {w : Z → X.C} (inf : ℵ₀ ≤ #H) (few : #(Arm.Coordinate A H) ≤ #H)
    (small : ∀ y, (A y).IsSmall κ #H) (sub : ∀ T : Type u, #T ≤ #H → FewSubsetNames B T ξ)
    (cur : HasFewFilters H X)
    (land : ∀ c : X.C → H → B, AreCodes X.K c → ∀ x : X.C, x ≠ ⊥ →
      Nonempty (Comparison κ X.K (Arm.base A H) (Arm.atTag A H)
        (Sum.elim (Arm.answer A H ∘ c) v) (Sum.elim id w) ξ x)) :
    ∃ F : BoundedLatticeHom (Arm.Product A H) X.C, Function.Surjective F ∧
      PreservesSmallJoins κ F ∧ IsFineNormal F (Arm.atTag A H) ∧
        (∀ b, F (Arm.base A H b) = X.K b) ∧ ∀ z, F (v z) = w z := by
  -- The product is centered over B by at most #H filters, and so each of its elements is a mixture
  -- of at most ξ given elements.
  obtain ⟨T, P, size, eq, _⟩ := Arm.exists_centering inf few small
  obtain ⟨I, f, num, lab⟩ := P.exists_represents (sub T size)
  rw [eq] at lab
  -- We code the elements of X by functions from H to B, and the comparisons give the measure F. It
  -- sends the element of the product which belongs to the code of x to x.
  obtain ⟨c, code⟩ := exists_codes cur
  obtain ⟨F, short, norm, base, same⟩ := exists_normal_measure num lab (land c code)
  exact ⟨F, fun x ↦ ⟨Arm.answer A H (c x), same (.inl x)⟩, short, norm, base, fun z ↦ same (.inr z)⟩

end TreeProperty.OneStep
