module

public import NoAronszajn.Forcing.TwoStepIterations

/-!
# Excluding all ranks at one level

Let μ be a singular strong limit cardinal. We now begin with the argument of Magidor and Shelah for
trees of height μ⁺ whose levels have size at most μ. In its first step one divides the set of labels
into cof μ many sets of size less than μ, and one wants to find a single rank i < cof μ such that
the labels in the i-th set suffice for cofinally many levels. An elementary embedding gives us a
node above all levels of the tree. For every level x this node is connected with the level x, and
the connection has some rank M(x) < cof μ. If the embedding were in V, then we would be done, since
some rank occurs for cofinally many x. But our embeddings lift only in a further extension, by a
partial ordering Q which is closed, and so M is merely a Q-name. What does it tell us about the
ground model?

**The idea.** Towards a contradiction, suppose that no single rank is enough. Then M can be pushed
away from every given rank i: for every condition q, and for every sufficiently high level y, there
is an extension of q which excludes that M(y) is i. Suppose for the moment that we work over V, that
Q is closed under descending sequences of length cof μ, and that y is high enough for all conditions
which will occur. Then we exclude one rank after the other at the level y, and a lower bound of the
resulting sequence of length cof μ excludes all ranks at once. This is absurd, since y must have
some rank. It remains to find the level y in advance. For this we ask for a little more: the
threshold above which y has to be depends only on q and i, and the extension of q can be chosen from
a list of at most μ many extensions which depends only on q and i as well. Since μ is a strong
limit, only μ many conditions can occur in our construction, provided that we choose the lower
bounds once and for all; and so there is a level y above all thresholds.

Now the difficulty. We have to carry this out over a partial ordering C which is neither closed nor
distributive. (In the application C contains the part of the iteration which precedes the given
index. It may add short sequences, and it may change the cofinality of μ.) The levels are compared
in V^C, the conditions of Q are given by C-names, and so are the descending sequences. Three things
have to be taken care of. First, the sequence which we construct is a sequence of names for elements
of Q, and not of elements of Q; so we have to ask for lower bounds of such sequences. Secondly,
there are far too many C-names. Here we use that the short sequences of V^C belong to an extension
by a factor P₁ of C with fewer than μ elements. This suffices for a family of μ many names in which
the construction takes place, and this family is the union of cof μ many sets of size less than μ.
Thirdly, the length of the construction needs some care. If the cofinality of μ is smaller in V^C
than in V, then an initial segment of a sequence along the old cofinality may already be cofinal,
and there is no reason to believe that its values belong to one of these small sets. We therefore
argue along the cofinality of μ as it is computed in V^C. It is an initial segment of the old one,
and all proper initial segments of our sequence are now bounded. It turns out that this is all we
need.

The upshot is `NewCofinality.not_all_ranks_excludable`. The theorem says nothing about trees or
about embeddings. It speaks about an arbitrary relation between ranks, levels and conditions, which
we read as "the condition q excludes the rank i at the level y", and it has two applications. In
SingularSuccessors/CofinalBranches the rank of a level comes from an ultrapower, as we have
described it here, and we obtain cofinal branches. In SingularSuccessors/AmalgamatedBranches we are
given a new branch through a tree of height μ⁺, and the rank of a level tells us which node of this
level lies on the branch, up to fewer than μ possibilities. There the theorem shows that a certain
quotient adds no new branches.

## Main definitions

* `HasFewShortSequences`: there are few names for sequences of length cof μ in sets of size less
  than μ.
* `NewCofinality.FitsCofinality`: it is forced that every sequence of ordinals below δ is bounded in
  δ, if its length is a proper initial segment of a given well-ordering.
* `NewCofinality.SequenceClosedName`, `NewCofinality.SequenceClosedQuotient`: names for a partial
  ordering, and for a quotient, which are closed for descending sequences of such a length.

## Main results

* `NewCofinality.exists_new_cofinality`: the cofinality of a cardinal, as computed in V^C.
* `NewCofinality.not_all_ranks_excludable`: if every single rank can be excluded at all high levels,
  then some condition excludes cofinally many ranks at one level. (The theorem is stated as a
  contradiction.)
-/

@[expose] public section

open Cardinal Set Order TauCeti.Forcing
open scoped Classical
universe u
noncomputable section

/-! ### A small family of names

In the recursion of this chapter we need a family of names for conditions which contains a given
name and which is closed under certain operations. It must not have more than μ members. We obtain
it as the union of an increasing sequence of sets K_i, for i < cof μ, all of which have size less
than μ. The crucial operation assigns to a sequence of names a name for a lower bound, for sequences
of length at most cof μ. But only few of these sequences are needed: we assume that V^C has the same
sequences of this kind as an extension of V by a partial ordering P₁ with fewer than μ elements. And
since μ is a strong limit cardinal, a set with fewer than μ elements has fewer than μ many P₁-names
for its short sequences.
-/

namespace TreeProperty
open Posets
variable {μ : Cardinal.{u}} {C D P₁ : Type u} [Preorder C] [Preorder P₁]

/-- Let μ be infinite. For every i < cof μ let G i be an operation which assigns to every subset of
X with fewer than μ elements another one. Then there is an increasing sequence of sets K i with
fewer than μ elements, all of which contain a given x₀, such that G j (K j) ⊆ K i for all j < i. -/
theorem exists_small_closure {X : Type u} (inf : ℵ₀ ≤ μ) (x₀ : X)
    (G : Idx μ.ord.cof → Set X → Set X) (small : ∀ j (V : Set X), #V < μ → #(G j V) < μ) :
    ∃ K : Idx μ.ord.cof → Set X, Monotone K ∧ (∀ i, x₀ ∈ K i) ∧ (∀ i, #(K i) < μ) ∧
      ∀ j i, j < i → G j (K j) ⊆ K i := by
  let K : Idx μ.ord.cof → Set X := WellFoundedLT.fix fun i K ↦
    insert x₀ (⋃ j : Iio i, K j j.property ∪ G j (K j j.property))
  have eq (i) : K i = insert x₀ (⋃ j : Iio i, K j ∪ G j (K j)) := WellFoundedLT.fix_eq _ i
  have sub {j i} (h : j < i) : K j ∪ G j (K j) ⊆ K i := by
    rw [eq i]
    exact (subset_iUnion (fun j : Iio i ↦ K j ∪ G j (K j)) ⟨j, h⟩).trans (subset_insert _ _)
  refine ⟨K, fun j i h ↦ ?_, fun i ↦ by rw [eq]; exact mem_insert _ _, fun i ↦ ?_,
    fun j i h ↦ subset_union_right.trans (sub h)⟩
  · rcases h.eq_or_lt with rfl | h
    · exact subset_rfl
    exact subset_union_left.trans (sub h)
  -- By induction on i, the set K i is the union of fewer than cof μ many sets which are smaller
  -- than μ. So it is smaller than μ.
  induction i using WellFoundedLT.induction with
  | ind i ih =>
    rw [eq]
    refine mk_insert_le.trans_lt (add_lt_of_lt inf ?_ (one_lt_aleph0.trans_le inf))
    have ci : #(Iio i) < μ.ord.cof := mk_predecessors_lt _ i
    refine (mk_iUnion_le _).trans_lt (mul_lt_of_lt inf (ci.trans_le (Ordinal.cof_ord_le μ)) ?_)
    exact Cardinal.iSup_lt_of_lt_cof_ord ci fun j ↦ (mk_union_le _ _).trans_lt
      (add_lt_of_lt inf (ih j.val j.property) (small _ _ (ih j.val j.property)))

/-- Two C-names are equal if they are decided in the same way by all conditions. -/
theorem ElementName.eq_of {m n : ElementName C D} (h : ∀ c x, m.read c x ↔ n.read c x) : m = n := by
  obtain ⟨r, _, _, _⟩ := m
  obtain ⟨r', _, _, _⟩ := n
  obtain rfl : r = r' := funext fun c ↦ funext fun x ↦ propext (h c x)
  rfl

/-- Say that C has few names for short sequences, with respect to μ, if and only if the following
holds. For every set X with fewer than μ elements there is a family S of fewer than μ many sequences
of names for elements of X, of length cof μ, such that every condition has an extension which forces
a given sequence of this kind to agree with a member of S. -/
def HasFewShortSequences (C : Type u) [Preorder C] (μ : Cardinal.{u}) : Prop :=
  ∀ X : Type u, #X < μ → ∃ S : Set (Idx μ.ord.cof → ElementName C X), #S < μ ∧
    ∀ (f : Idx μ.ord.cof → ElementName C X) (c : C), ∃ r ≤ c, ∃ g ∈ S,
      ∀ i, ∀ t ≤ r, ∀ x y, (f i).read t x → (g i).read t y → x = y

/-- Let μ be a singular strong limit cardinal, and suppose that the sequences of length at most cof
μ in V^C belong to the extension by a factor P₁ of C with fewer than μ elements. Then C has few
names for short sequences. -/
theorem Posets.AddsNoSequences.hasFewShortSequences {η : Projection C P₁}
    (reads : AddsNoSequences η (succ μ.ord.cof)) (sl : μ.IsStrongLimit) (sm : μ.ord.cof < μ)
    (few : #P₁ < μ) : HasFewShortSequences C μ := by
  intro X sX
  refine ⟨range fun (φ : Idx μ.ord.cof → ElementName P₁ X) i ↦ η.pullName (φ i),
    mk_range_le.trans_lt ?_, fun f c ↦ ?_⟩
  -- A sequence of P₁-names is determined by the set of all triples (i,p,x) such that p decides the
  -- i-th name to be x.
  · refine (mk_le_of_injective (f := fun φ : Idx μ.ord.cof → ElementName P₁ X ↦
      {z : Idx μ.ord.cof × P₁ × X | (φ z.1).read z.2.1 z.2.2}) fun φ ψ e ↦ funext fun i ↦
        ElementName.eq_of fun p x ↦ iff_of_eq (congrArg ((i, p, x) ∈ ·) e)).trans_lt ?_
    rw [mk_set]
    exact sl.isStrongPrelimit (prod_small sl.aleph0_le ((mk_ord_toType _).trans_lt sm)
      (prod_small sl.aleph0_le few sX))
  obtain ⟨r, hr, g, hg⟩ := reads _ X ((mk_ord_toType _).trans_lt (lt_succ _)) f c
  exact ⟨r, hr, _, ⟨g, rfl⟩, hg⟩

end TreeProperty

/-! ### The cofinality in V^C

Let δ be an infinite cardinal. A forcing C may add cofinal sequences in δ which are shorter than the
cofinality of δ in V. In V^C we would choose the shortest one; in terms of names, we have to go to
an extension r of a given condition, and we obtain an initial segment A of δ and a sequence of
names, indexed by A, which r forces to be cofinal. Then all sequences of names whose length is a
proper initial segment of A are bounded below δ. We say that an initial segment A of δ with this
property *fits*.
-/

namespace TreeProperty.NewCofinality
open Posets Iterations
variable {μ δ : Cardinal.{u}} {E C : Type u} [Preorder C]

/-- Say that a set A of ordinals below δ fits at c if and only if, for every i ∈ A and for all names
f j for ordinals below δ, where j < i, there is a name for an ordinal below δ which c forces to be
larger than every f j. -/
def FitsCofinality (δ : Cardinal.{u}) (c : C) (A : Set (Idx δ)) : Prop :=
  ∀ i ∈ A, ∀ f : Idx δ → ElementName C (Idx δ), ∃ n : ElementName C (Idx δ),
    ∀ s ≤ c, ∀ j < i, ∀ x y, (f j).read s x → n.read s y → x < y

/-- What fits at c also fits at every extension of c, and so does every subset. -/
theorem FitsCofinality.mono {c r : C} {A A' : Set (Idx δ)} (h : FitsCofinality δ c A) (l : r ≤ c)
    (sub : A' ⊆ A) : FitsCofinality δ r A' :=
  fun i hi f ↦ (h i (sub hi) f).imp fun _ k s hs ↦ k s (hs.trans l)

/-- The cofinality of δ as computed in V^C, for an infinite cardinal δ. Below every condition c
there are a condition r, an initial segment A of δ which fits at r, and names h i for ordinals below
δ, such that r forces the h i with i ∈ A to be cofinal in δ. -/
theorem exists_new_cofinality (inf : ℵ₀ ≤ δ) (c : C) :
    ∃ r ≤ c, ∃ A, IsLowerSet A ∧ FitsCofinality δ r A ∧ ∃ h : Idx δ → ElementName C (Idx δ),
      ∀ s ≤ r, ∀ x, ∃ t ≤ s, ∃ i ∈ A, ∃ z, (h i).read t z ∧ x ≤ z := by
  have _ : Nonempty (Idx δ) :=
    mk_ne_zero_iff.mp (by rw [mk_ord_toType]; exact (aleph0_pos.trans_le inf).ne')
  -- Let D be the set of all i < δ such that some extension of c forces a sequence of length i to be
  -- cofinal in δ.
  let D : Set (Idx δ) := {i | ∃ r ≤ c, ∃ h : Idx δ → ElementName C (Idx δ),
    ∀ s ≤ r, ∀ x, ∃ t ≤ s, ∃ j ∈ Iio i, ∃ z, (h j).read t z ∧ x ≤ z}
  -- Claim. Every set of ordinals outside of D fits. For otherwise some extension of c would force a
  -- sequence of length i to be cofinal, for some i outside of D.
  have fits {r : C} (hr : r ≤ c) {A : Set (Idx δ)} (h : ∀ i ∈ A, i ∉ D) :
      FitsCofinality δ r A := by
    intro i hi f
    obtain ⟨n, hn⟩ := ElementName.choose_below r
      (fun s y ↦ ∀ t ≤ s, ∀ j < i, ∀ x, (f j).read t x → x < y) (fun s hs ↦ by
        by_contra! no
        exact h i hi ⟨s, hs.trans hr, f, no⟩) fun l h t ht ↦ h t (ht.trans l)
    exact ⟨n, fun s hs j hj x y hx hy ↦ hn s hs y hy s le_rfl j hj x hx⟩
  -- If D has a least element m, then the ordinals below m form the required initial segment. If D
  -- is empty, then we may take the whole of δ, and the canonical names for its elements.
  by_cases e : D.Nonempty
  · obtain ⟨m, ⟨r, hr, h, cofinal⟩, least⟩ := wellFounded_lt.has_min D e
    exact ⟨r, hr, Iio m, IsLowerSet.Iio m, fits hr fun i hi hD ↦ least i hD hi, h, cofinal⟩
  exact ⟨c, le_rfl, univ, isLowerSet_univ, fits le_rfl fun i _ h ↦ e ⟨i, h⟩,
    fun i ↦ ElementName.const C i, fun s _ x ↦ ⟨s, le_rfl, x, trivial, x, rfl, le_rfl⟩⟩

/-! ### Descending sequences of names

We consider a set E of conditions and a name for a partial ordering of E. Not every element of E has
to be a condition in the sense of V^C. We therefore have in addition the relation `val c x`, which
says that x is a condition as far as c is concerned. An example is a quotient E/C, where x is a
condition at c if c is below the projection of x. We ask for lower bounds only of those descending
sequences whose length fits in the sense above.
-/

/-- A C-name for a partial ordering of the elements of E, together with a name for the set of those
elements which are conditions. We read `val c x` as "c forces that x is a condition", and le c x y
as "c forces that x extends y". Names for descending sequences of conditions have lower bounds,
provided that the length of the sequence is an initial segment of δ which fits. -/
structure SequenceClosedName (δ : Cardinal.{u}) (val : C → E → Prop) extends PosetName C E where
  true_mono : ∀ {c r x}, r ≤ c → val c x → val r x
  /-- Let A be a nonempty initial segment of δ which fits at c. Suppose that c forces the f i, for i
  ∈ A, to be conditions and to form a descending sequence. Then some r ≤ c forces a single q ∈ E to
  be a condition below all these f i. -/
  closed : ∀ A : Set (Idx δ), IsLowerSet A → A.Nonempty → ∀ (f : Idx δ → ElementName C E) (c : C),
    FitsCofinality δ c A → (∀ i ∈ A, ∀ r ≤ c, ∀ x, (f i).read r x → ∃ t ≤ r, val t x) →
    (∀ i j, i ≤ j → j ∈ A → ∀ r ≤ c, ∀ x y, (f i).read r x → (f j).read r y → le r y x) →
    ∃ r ≤ c, ∃ q, val r q ∧ ∀ t ≤ r, ∀ i ∈ A, ∀ y, (f i).read t y → le t q y

/-- The condition c forces that x belongs to the quotient E/C. -/
abbrev TrueAt [Preorder E] (π : Projection E C) (c : C) (x : E) : Prop := c ≤ π x

/-- A C-name for the ordering of the quotient E/C, where π is the projection from E to C. It is
coarser than the ordering of E. If c forces that x and y belong to the quotient and that x extends
y, then x and y have a common extension in E whose projection is compatible with c. The lower bounds
are those of `SequenceClosedName`. -/
structure SequenceClosedQuotient [Preorder E] (δ : Cardinal.{u}) (π : Projection E C) extends
    SequenceClosedName δ (TrueAt π) where
  ext : ∀ {c x y}, x ≤ y → le c x y
  /-- If x and y belong to the quotient at c, and if c forces that x extends y, then some r ≤ c
  forces a common extension of x and y in E to belong to the quotient. -/
  meet : ∀ {c x y}, c ≤ π x → c ≤ π y → le c x y → ∃ r ≤ c, ∃ w ≤ x, w ≤ y ∧ r ≤ π w
  refl := fun _ _ ↦ ext le_rfl
  true_mono := fun l h ↦ l.trans h

variable {val : C → E → Prop}

/-- The names for conditions which extend e, as forced by c. -/
def Terms (H : SequenceClosedName δ val) (c : C) (e : E) : Type u :=
  {m : ElementName C E // ∀ r ≤ c, ∀ x, m.read r x → (∃ t ≤ r, val t x) ∧ H.le r x e}

/-- Let e be a condition at c, let φ j for j < i be names for conditions below e, and suppose that
the ordinals below i fit at c. Then there is one name w for a condition below e which is a lower
bound at all conditions r ≤ c at once: if r forces the sequence to be descending, then r forces the
value of w to be below all members of the sequence. -/
theorem exists_lower_bound_name (H : SequenceClosedName δ val) {c : C} {e : E} (start : val c e)
    {i : Idx δ} (fit : FitsCofinality δ c (Iio i)) (φ : Idx δ → Terms H c e) :
    ∃ w : Terms H c e, ∀ r ≤ c,
      (∀ j k, j ≤ k → k < i → H.onNames.le r (φ k).val (φ j).val) →
        ∀ j < i, H.onNames.le r w.val (φ j).val := by
  let Desc (r : C) := ∀ j k, j ≤ k → k < i → H.onNames.le r (φ k).val (φ j).val
  -- If some extension of s forces that the sequence is descending, then we take a lower bound below
  -- a further extension. Otherwise the value of the name does not matter, and we take e.
  obtain ⟨w, hw⟩ := ElementName.choose_below c (fun s q ↦ val s q ∧ H.le s q e ∧
      ∀ r ≤ s, Desc r → ∀ j < i, ∀ y, (φ j).val.read r y → H.le r q y) (by
    intro s hs
    by_cases h : ∃ r ≤ s, Desc r ∧ (Iio i).Nonempty
    · obtain ⟨r, hr, dec, j₀, hj₀⟩ := h
      have rc := hr.trans hs
      obtain ⟨t, ht, q, hq, low⟩ := H.closed (Iio i) (IsLowerSet.Iio i) ⟨j₀, hj₀⟩
        (fun j ↦ (φ j).val) r (fit.mono rc subset_rfl)
        (fun j _ v hv x hx ↦ ((φ j).property v (hv.trans rc) x hx).1)
        fun j k l hk v hv x y hx hy ↦ dec j k l hk v hv y x hy hx
      refine ⟨t, ht.trans hr, q, hq, H.dense fun v hv ↦ ?_, fun v hv _ ↦ low v hv⟩
      obtain ⟨w, hw, y, hy⟩ := (φ j₀).val.dense v
      have wt := hw.trans hv
      exact ⟨w, hw, H.trans (low w wt j₀ hj₀ y hy)
        ((φ j₀).property w (wt.trans (ht.trans rc)) y hy).2⟩
    exact ⟨s, le_rfl, e, H.true_mono hs start, H.refl _ _, fun r hr dec j hj ↦
      (h ⟨r, hr, dec, j, hj⟩).elim⟩) fun l h ↦
        ⟨H.true_mono l h.1, H.mono l h.2.1, fun r hr ↦ h.2.2 r (hr.trans l)⟩
  exact ⟨⟨w, fun r hr x hx ↦ ⟨⟨r, le_rfl, (hw r hr x hx).1⟩, (hw r hr x hx).2.1⟩⟩,
    fun r hr dec j hj s hs x y hx hy ↦ (hw s (hs.trans hr) x hx).2.2 s le_rfl
      (fun j k l hk ↦ H.onNames.mono hs (dec j k l hk)) j hj y hy⟩

/-! ### The recursion

This is the heart of the chapter. We have to exclude all ranks at a level y which is chosen in
advance. The names for conditions which may occur are taken from the union of the sets K_i, and y is
above the thresholds of all of them. In step i we are given names for the conditions chosen in the
earlier steps. Since the sequence fits, their values belong to a single set K_m. There are only few
names for short sequences of elements of K_m, and so a lower bound of the sequence, which was fixed
in advance, belongs to K_n for n > m. From the list which goes with this lower bound we choose an
extension which excludes the next rank.
-/

/-- The recursion. Let μ be a singular strong limit cardinal, let C preserve the regularity of μ⁺
and have few names for short sequences, and let H be closed for names of descending sequences whose
length fits cof μ. We read `Ex i y c q` as "c forces that the condition q excludes the rank i at the
level y". Then the following cannot all be true: extensions exclude what has been excluded (`exb`);
the ranks which a condition below e₀ excludes at one level are bounded (`hit`); and for every
condition q below e₀ and every rank i there are, below some extension of the given condition of C, a
level l and μ many names for extensions of q such that, for every level y above l, one of these
names excludes the rank i at y (`pr`). -/
theorem not_all_ranks_excludable (H : SequenceClosedName μ.ord.cof val) (sl : μ.IsStrongLimit)
    (sm : μ.ord.cof < μ) (short : HasFewShortSequences C μ)
    (safe : PosetPreservesRegular C (succ μ)) (Ex : Idx μ.ord.cof → Idx (succ μ) → C → E → Prop)
    (exb : ∀ {i y c q r}, val c q → val c r → H.le c r q → Ex i y c q → Ex i y c r) {e₀ : E}
    {b₀ : C} (start : val b₀ e₀)
    (hit : ∀ c ≤ b₀, ∀ q, val c q → H.le c q e₀ → ∀ y,
      ∃ r ≤ c, ∃ i₀, ∀ t ≤ r, ∀ i, i₀ ≤ i → ¬Ex i y t q)
    (pr : ∀ c ≤ b₀, ∀ q, val c q → H.le c q e₀ → ∀ i,
      ∃ r ≤ c, ∃ (l : Idx (succ μ)) (next : Idx μ → ElementName C E),
        (∀ k, ∀ s ≤ r, ∀ x, (next k).read s x → (∃ t ≤ s, val t x) ∧ H.le s x q) ∧
        ∀ y, l < y → ∀ v ≤ r, ∃ w ≤ v, ∃ k, ∀ s ≤ w, ∀ x, (next k).read s x → Ex i y s x) :
    False := by
  -- The strategy is as follows. We fix the cofinality of μ in V^C, given by a cofinal sequence h of
  -- names along an initial segment A of cof μ. We build a family U of at most μ many names for
  -- conditions below e₀, and we choose one level y above the thresholds of all of them. Then we
  -- construct a descending sequence of names in U, along A, such that the i-th member excludes the
  -- rank h i at the level y. A lower bound of this sequence excludes cofinally many ranks at y, and
  -- this contradicts `hit`.
  have inf := sl.aleph0_le
  have reg := isRegular_cof (isSuccLimit_ord inf)
  have ce : #(Idx μ.ord.cof) < μ := (mk_ord_toType _).trans_lt sm
  have _ : NoMaxOrder (Idx μ.ord.cof) := noMaxOrder reg.aleph0_le
  have _ : Nonempty (Idx μ.ord.cof) := mk_ne_zero_iff.mp (by rw [mk_ord_toType]; exact reg.pos.ne')
  obtain ⟨c₀, h₀, A, lowA, fit, h, cofinal⟩ := exists_new_cofinality (C := C) reg.aleph0_le b₀
  let R := H.onNames
  let X := Terms H c₀ e₀
  let x₀ : X := ⟨ElementName.const C e₀, by
    rintro r hr _ rfl
    exact ⟨⟨r, le_rfl, H.true_mono (hr.trans h₀) start⟩, H.refl _ _⟩⟩
  let flat (m : ElementName C X) : X := ⟨m.bind Subtype.val, by
    rintro r hr x ⟨u, _, k⟩
    exact u.property r hr x k⟩
  -- By mixing we obtain the following from `pr`. For a name q in X and a rank i there are a name
  -- `thr q i` for a level and μ many names `next q i k` in X such that, wherever y is above the
  -- first one, some `next q i k` extends q and excludes the rank i at y.
  have step (q : X) (i : Idx μ.ord.cof) : ∃ (thr : ElementName C (Idx (succ μ))) (next : Idx μ → X),
      ∀ y, ∀ c ≤ c₀, (∀ s ≤ c, ∀ l, thr.read s l → l < y) → ∃ w ≤ c, ∃ k,
        R.le w (next k).val q.val ∧ ∀ s ≤ w, ∀ x, (next k).val.read s x → Ex i y s x := by
    obtain ⟨m, hm⟩ := ElementName.choose_below c₀
      (fun r (D : Idx (succ μ) × (Idx μ → ElementName C E)) ↦ ∃ x, q.val.read r x ∧
        (∀ k, ∀ s ≤ r, ∀ x', (D.2 k).read s x' → (∃ t ≤ s, val t x') ∧ H.le s x' x) ∧
        ∀ y, D.1 < y → ∀ v ≤ r, ∃ w ≤ v, ∃ k, ∀ s ≤ w, ∀ x', (D.2 k).read s x' → Ex i y s x')
      (fun c hc ↦ by
        obtain ⟨c₁, h₁, x, hx⟩ := q.val.dense c
        obtain ⟨⟨c₂, h₂, v⟩, le⟩ := q.property c₁ (h₁.trans hc) x hx
        obtain ⟨r, hr, l, next, k⟩ :=
          pr c₂ (((h₂.trans h₁).trans hc).trans h₀) x v (H.mono h₂ le) i
        exact ⟨r, (hr.trans h₂).trans h₁, (l, next), x, q.val.mono (hr.trans h₂) hx, k⟩)
      fun l ⟨x, hx, ok, ex⟩ ↦ ⟨x, q.val.mono l hx, fun k s hs ↦ ok k s (hs.trans l),
        fun y hy v hv ↦ ex y hy v (hv.trans l)⟩
    refine ⟨m.map Prod.fst, fun k ↦ ⟨m.bind fun D ↦ D.2 k, ?_⟩, fun y c hc hy ↦ ?_⟩
    · rintro r hr x' ⟨D, hD, k'⟩
      obtain ⟨x, hx, ok, _⟩ := hm r hr D hD
      obtain ⟨v, le⟩ := ok k r le_rfl x' k'
      exact ⟨v, H.trans le (q.property r hr x hx).2⟩
    obtain ⟨r, hr, D, hD⟩ := m.dense c
    obtain ⟨x, hx, ok, ex⟩ := hm r (hr.trans hc) D hD
    obtain ⟨w, hw, k, ex⟩ := ex y (hy r hr D.1 ⟨D, hD, rfl⟩) r le_rfl
    have rd {s : C} (hs : s ≤ w) {x'} (k' : (m.bind fun D ↦ D.2 k).read s x') :
        (D.2 k).read s x' := by
      obtain ⟨D', h', k'⟩ := k'
      rwa [m.unique h' (m.mono (hs.trans hw) hD)] at k'
    refine ⟨w, hw.trans hr, k, fun s hs x' z k' hz ↦ ?_, fun s hs x' k' ↦ ex s hs x' (rd hs k')⟩
    rw [q.val.unique hz (q.val.mono (hs.trans hw) hx)]
    exact (ok k s (hs.trans hw) x' (rd hs k')).2
  choose thr next go using step
  -- We also fix a lower bound `low i φ` for every sequence φ of names in X of length i.
  have _ : Nonempty (Terms H c₀ e₀) := ⟨x₀⟩
  choose! low lowest using fun (i : Idx μ.ord.cof) (hi : i ∈ A) (φ : Idx μ.ord.cof → X) ↦
    exists_lower_bound_name H (H.true_mono h₀ start)
      (fit.mono le_rfl fun _ l ↦ lowA (mem_Iio.mp l).le hi) φ
  -- Now we come to the family U. It is the union of sets K i which are smaller than μ. They contain
  -- x₀, and they are closed, in the sense explained above, under the names `next q i k` and under
  -- the lower bounds of those sequences which belong to a small family S.
  choose! S small dense using fun (V : Set X) (sV : #V < μ) ↦ short V sV
  obtain ⟨T, Tm, Ts, Tc⟩ := exists_small_pieces inf (mk_ord_toType μ).le
  obtain ⟨K, Km, K₀, Ks, grow⟩ := exists_small_closure inf x₀ (fun j V ↦
      range (fun z : V × Idx μ.ord.cof × T j ↦ next z.1 z.2.1 z.2.2) ∪
        range fun z : Idx μ.ord.cof × S V ↦ low z.1 fun j ↦ flat ((z.2.val j).map Subtype.val))
    fun j V sV ↦ (mk_union_le _ _).trans_lt (add_lt_of_lt inf
      (mk_range_le.trans_lt (prod_small inf sV (prod_small inf ce (Ts j))))
      (mk_range_le.trans_lt (prod_small inf ce (small V sV))))
  let U : Set X := ⋃ i, K i
  choose rk hrk using fun u : U ↦ mem_iUnion.mp u.property
  let top : U := ⟨x₀, mem_iUnion.mpr ⟨Classical.arbitrary _, K₀ _⟩⟩
  -- The union U has size at most μ. So some extension of c₀ decides a level y above all thresholds.
  obtain ⟨n, above⟩ := exists_name_above safe (I := U × Idx μ.ord.cof) ((prod_bound inf
    (union_bound inf ce.le _ fun i ↦ (Ks i).le) ce.le).trans_lt (lt_succ μ)) fun z ↦ thr z.1 z.2
  obtain ⟨c₁, hc₁, y, hy⟩ := n.dense c₀
  -- We construct a sequence of names for elements of U, along A. The value of the i-th member has
  -- to exclude the rank h i at the level y. (Nothing is required for i outside of A; for this
  -- reason we carry the index i along.)
  let good (i : Idx μ.ord.cof) (m : Idx μ.ord.cof × ElementName C U) := m.1 = i ∧ (i ∈ A →
    ∀ c ≤ c₁, ∀ u, m.2.read c u → ∀ k, (h i).read c k → ∀ x, u.val.val.read c x → Ex k y c x)
  let dec (m m' : Idx μ.ord.cof × ElementName C U) := m'.1 ∈ A → ∀ c ≤ c₁, ∀ u v, m.2.read c u →
    m'.2.read c v → R.le c v.val.val u.val.val
  have _ : Nonempty (Idx μ.ord.cof × ElementName C U) :=
    ⟨(Classical.arbitrary _, ElementName.const C top)⟩
  obtain ⟨f, ex, desc⟩ := exists_recursive_sequence good (fun _ _ ↦ dec) (by
    intro i f₀ hf hd
    by_cases hi : i ∈ A
    swap
    · exact ⟨(i, ElementName.const C top), ⟨rfl, fun k ↦ (hi k).elim⟩, fun _ k ↦ (hi k).elim⟩
    -- Let f j be the members which have been constructed, for j < i.
    let f (j : Idx μ.ord.cof) : ElementName C U :=
      if l : j < i then (f₀ ⟨j, l⟩).2 else ElementName.const C top
    have eq (j : Iio i) : f j = (f₀ j).2 := dite_eq_left j.property
    have desc (j k) (l : j < k) (ki : k < i) : ∀ c ≤ c₁, ∀ u v, (f j).read c u → (f k).read c v →
        R.le c v.val.val u.val.val := by
      rw [eq ⟨j, l.trans ki⟩, eq ⟨k, ki⟩]
      exact hd ⟨j, l.trans ki⟩ ⟨k, ki⟩ l (by rw [(hf ⟨k, ki⟩).1]; exact lowA ki.le hi)
    -- By mixing it suffices to find a value for the next member at some extension of a given
    -- condition c.
    obtain ⟨b, hb⟩ := ElementName.choose_below c₁ (fun c (u : U) ↦
        (∀ s ≤ c, ∀ k, (h i).read s k → ∀ x, u.val.val.read s x → Ex k y s x) ∧
        ∀ s ≤ c, ∀ j < i, ∀ v, (f j).read s v → R.le s u.val.val v.val.val) (by
      intro c hc
      -- Since the sequence fits, the indices rk (f j) for j < i have a bound m, which we decide. So
      -- all earlier members have their values in the single set K m.
      obtain ⟨p, hp⟩ := fit i hi fun j ↦ (f j).map rk
      obtain ⟨d₁, hd₁, m, hm⟩ := p.dense c
      have inside {j} (l : j < i) {s} (hs : s ≤ d₁) {v} (hv : (f j).read s v) : v.val ∈ K m :=
        Km (hp s (hs.trans (hd₁.trans (hc.trans hc₁))) j l _ m ⟨v, hv, rfl⟩ (p.mono hs hm)).le
          (hrk v)
      -- There are few names for sequences of elements of K m. So below some extension the sequence
      -- of the f j agrees with a sequence g which has a lower bound in K m', for m' > m. Let φ j be
      -- the j-th member of g, as an element of X.
      let cut (u : U) : K m := if l : u.val ∈ K m then ⟨u.val, l⟩ else ⟨x₀, K₀ m⟩
      obtain ⟨d₂, hd₂, g, hg, agree⟩ := dense (K m) (Ks m) (fun j ↦ (f j).map cut) d₁
      let φ (j : Idx μ.ord.cof) : X := flat ((g j).map Subtype.val)
      have dc := (hd₂.trans hd₁).trans hc
      have same {j} (l : j < i) {s} (hs : s ≤ d₂) {v} (hv : (f j).read s v) :
          R.le s (φ j).val v.val.val ∧ R.le s v.val.val (φ j).val := by
        have eq {r} (hr : r ≤ s) {x} (k : (φ j).val.read r x) : v.val.val.read r x := by
          obtain ⟨_, ⟨u, hu, rfl⟩, k⟩ := k
          have := agree j r (hr.trans hs) _ _ ⟨v, (f j).mono hr hv, rfl⟩ hu
          rw [show cut v = ⟨v.val, _⟩ from dite_eq_left (inside l (hs.trans hd₂) hv)] at this
          rwa [← this] at k
        exact ⟨fun r hr a b ha hb ↦ v.val.val.unique (eq hr ha) hb ▸ H.refl _ _,
          fun r hr a b ha hb ↦ v.val.val.unique (eq hr hb) ha ▸ H.refl _ _⟩
      have below := lowest i hi φ d₂ (dc.trans hc₁) fun j k l ki ↦ R.dense fun r hr ↦ by
        obtain ⟨s, hs, v, hv⟩ := (f j).dense r
        obtain ⟨t, ht, w, hw⟩ := (f k).dense s
        have td := (ht.trans hs).trans hr
        have hv := (f j).mono ht hv
        refine ⟨t, ht.trans hs, R.trans (same ki td hw).1
          (R.trans ?_ (same (l.trans_lt ki) td hv).2)⟩
        rcases l.eq_or_lt with rfl | l
        · rw [(f j).unique hw hv]
          exact R.refl _ _
        exact desc j k l ki t (td.trans dc) v w hv hw
      obtain ⟨m', mm'⟩ := exists_gt m
      have inK : low i φ ∈ K m' := grow m m' mm' (.inr ⟨(i, ⟨g, hg⟩), rfl⟩)
      -- Now we decide the rank k₀ = h i. Since y is above the threshold which belongs to the lower
      -- bound and to k₀, one of the μ many extensions of the lower bound excludes the rank k₀ at
      -- the level y. This extension belongs to U as well, and it is the value which we wanted.
      obtain ⟨d₃, hd₃, k₀, hk₀⟩ := (h i).dense d₂
      obtain ⟨r, hr, k, le, ex⟩ := go (low i φ) k₀ y d₃ (hd₃.trans (dc.trans hc₁))
        fun s hs l hl ↦ above (⟨_, mem_iUnion.mpr ⟨m', inK⟩⟩, k₀) s l y hl
          (n.mono (hs.trans (hd₃.trans dc)) hy)
      obtain ⟨l, hl⟩ := Tc k
      obtain ⟨m'', mm''⟩ := exists_gt (max m' l)
      have inK' : next (low i φ) k₀ k ∈ K m'' := grow _ m'' mm'' (.inl
        ⟨(⟨_, Km (le_max_left _ _) inK⟩, k₀, ⟨k, Tm (le_max_right _ _) hl⟩), rfl⟩)
      have rd := hr.trans hd₃
      refine ⟨r, rd.trans (hd₂.trans hd₁), ⟨_, mem_iUnion.mpr ⟨m'', inK'⟩⟩,
        fun s hs k' hk' x hx ↦ ?_, fun s hs j l v hv ↦ R.trans (R.mono hs le)
          (R.trans (R.mono (hs.trans rd) (below j l)) (same l (hs.trans rd) hv).1)⟩
      rw [(h i).unique hk' ((h i).mono (hs.trans hr) hk₀)]
      exact ex s hs x hx) fun l k ↦ ⟨fun s hs ↦ k.1 s (hs.trans l), fun s hs ↦ k.2 s (hs.trans l)⟩
    exact ⟨(i, b), ⟨rfl, fun _ c hc u hu ↦ (hb c hc u hu).1 c le_rfl⟩, fun j _ c hc u v hu hv ↦
      (hb c hc v hv).2 c le_rfl j j.property u (by rwa [eq])⟩)
  -- It remains to derive the contradiction. Since A fits, the whole sequence has a lower bound q,
  -- and q is below e₀.
  let F (i : Idx μ.ord.cof) : X := flat ((f i).2.map Subtype.val)
  have rdF {i : Idx μ.ord.cof} {r : C} {x : E} (hx : (F i).val.read r x) :
      ∃ u : U, (f i).2.read r u ∧ u.val.val.read r x := by
    obtain ⟨_, ⟨u, hu, rfl⟩, ha⟩ := hx
    exact ⟨u, hu, ha⟩
  obtain ⟨_, _, i₁, hi₁, _⟩ := cofinal c₀ le_rfl (Classical.arbitrary _)
  obtain ⟨r, hr, q, hq, below⟩ := H.closed A lowA ⟨i₁, hi₁⟩ (fun i ↦ (F i).val) c₁
    (fit.mono hc₁ subset_rfl) (fun i _ t ht x hx ↦ ((F i).property t (ht.trans hc₁) x hx).1) (by
      intro i j l hj t ht x z hx hz
      rcases l.eq_or_lt with rfl | l
      · rw [(F i).val.unique hx hz]
        exact H.refl _ _
      obtain ⟨u, hu, k⟩ := rdF hx
      obtain ⟨v, hv, k'⟩ := rdF hz
      exact desc i j l ((ex j).1.symm ▸ hj) t ht u v hu hv t le_rfl z x k' k)
  have rc := (hr.trans hc₁).trans h₀
  have start' : H.le r q e₀ := H.dense fun s hs ↦ by
    obtain ⟨t, ht, x, hx⟩ := (F i₁).val.dense s
    exact ⟨t, ht, H.trans (below t (ht.trans hs) i₁ hi₁ x hx)
      ((F i₁).property t ((ht.trans hs).trans (hr.trans hc₁)) x hx).2⟩
  -- By `hit` the ranks which q excludes at the level y are bounded by some i₀. But h is cofinal, so
  -- that some h i is at least i₀. The rank h i is excluded by the i-th member of the sequence, and
  -- therefore by q, a contradiction.
  obtain ⟨s₀, hs₀, i₀, no⟩ := hit r rc q hq start' y
  obtain ⟨s, hs, i, hi, z, hz, iz⟩ := cofinal s₀ ((hs₀.trans hr).trans hc₁) i₀
  obtain ⟨t₀, ht₀, x, hx⟩ := (F i).val.dense s
  obtain ⟨t, ht, v⟩ := ((F i).property t₀ ((ht₀.trans hs).trans ((hs₀.trans hr).trans hc₁)) x hx).1
  have ts := ht.trans ht₀
  have tr := (ts.trans hs).trans hs₀
  have hx := (F i).val.mono ht hx
  obtain ⟨u, hu, k⟩ := rdF hx
  exact no t (ts.trans hs) z iz (exb v (H.true_mono tr hq) (below t tr i hi x hx)
    ((ex i).2 hi t (tr.trans hr) u hu z ((h i).mono ts hz) x k))

end TreeProperty.NewCofinality
