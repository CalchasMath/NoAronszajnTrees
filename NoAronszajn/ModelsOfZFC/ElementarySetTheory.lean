module

public import NoAronszajn.ModelsOfZFC.Formulas

/-!
# Elementary set theory in a model of ZFC

Let (M,E) be a model of ZFC. We develop the very beginnings of set theory inside M: ordered pairs,
functions, ordinals, and the comparison of sizes. All this is well known, and the reader may skip
the proofs. Why do we not refer to the library? The relation E need not be well-founded, and so the
model need not be isomorphic to a transitive class of sets. Every notion has to be read inside M.
For example, an ordinal of the model is a linear ordering, but as seen from outside it need not be a
well-ordering; all we know is that every nonempty definable subset has a least element.

**Conventions.** The names of the theorems in this chapter and in the next one begin with `ZFC`, and
their first argument is the hypothesis that (M,E) is a model of ZFC. If we apply Separation to a
predicate which contains parameters, then we write P(q,u), where q is the finite sequence of the
parameters; the predicate P itself has to be definable.

**Sizes.** The statement compares sizes by injective functions. In our applications another notion
is more convenient. We say that a class P has size at most i if there is a set of ordered pairs
which assigns to every element of P at least one index j ∈ i, such that different elements have no
common index. If i is an ordinal, then we may take the least index of every element. So for a set
both notions agree.

## Main definitions

* `Definable`: predicates which are given by a formula.
* `SizeAtMost`: a class has size at most i.

## Main results

* `ZFC.pair`, `ZFC.inj`: there are ordered pairs, and they determine their components.
* `ZFC.sep`, `ZFC.graph`, `ZFC.function`: sets, relations and functions which are given by definable
  predicates.
* `ZFC.least`, `ZFC.induction`, `ZFC.trichotomy`: least elements, induction on ordinals, and the
  comparison of two ordinals.
* `ZFC.sizeAtMost_of_injects`, `ZFC.injects_of_sizeAtMost`: the two ways to compare sizes agree.
* `ZFC.cantor`, `ZFC.exists_isOmega1`: Cantor's theorem; the first uncountable ordinal, if there is
  an uncountable one.
-/

@[expose] public section

namespace NoAronszajn
open OneFormula

variable {M : Type*} {E : M → M → Prop}

/-- Say that the predicate P of n variables is definable if and only if some formula defines it in
(M,E). -/
abbrev Definable (E : M → M → Prop) (n : ℕ) (P : (Fin n → M) → Prop) : Prop := OneFormula E E n P P

/-- Say that the class P has size at most i if and only if some set r of ordered pairs assigns to
every element of P an index j ∈ i, such that different elements of P have no common index. -/
def SizeAtMost (E : M → M → Prop) (i : M) (P : M → Prop) : Prop :=
  ∃ r, (∀ x, P x → ∃ j, E j i ∧ Rel E r x j) ∧
    ∀ j x y, P x → P y → Rel E r x j → Rel E r y j → x = y

/-- A class which is contained in a class of size at most i has size at most i. -/
theorem SizeAtMost.mono {i : M} {P Q : M → Prop} (h : SizeAtMost E i Q) (sub : ∀ x, P x → Q x) :
    SizeAtMost E i P := by
  obtain ⟨r, a, b⟩ := h
  exact ⟨r, fun x m ↦ a x (sub x m), fun j x y hx hy ↦ b j x y (sub x hx) (sub y hy)⟩

/-- The elements of an ordinal are ordinals. -/
theorem IsOrdinal.mem {a b : M} (h : IsOrdinal E a) (k : E b a) : IsOrdinal E b :=
  ⟨h.2 b k, fun x hx ↦ h.2 x (h.1 b k x hx)⟩

/-- An element of an element of the ordinal c is an element of c. -/
theorem IsOrdinal.trans {a b c : M} (h : IsOrdinal E c) (k : E a b) (l : E b c) : E a c :=
  h.1 b l a k

namespace ZFC
variable (z : ZFC E) {m : ℕ} (q : Fin m → M)
include z

/-! ### Pairs

An ordered pair is a set of the form {{a},{a,b}}. It exists by the axiom of pairing, and it
determines its components.
-/

/-- Two sets with the same elements are equal. -/
theorem ext {x y : M} (h : ∀ u, E u x ↔ E u y) : x = y := z.extensionality x y h

/-- The set {a} exists. -/
theorem single (a : M) : ∃ s, ∀ u, E u s ↔ u = a := by
  obtain ⟨s, h⟩ := z.pairing a a
  exact ⟨s, fun u ↦ (h u).trans or_self_iff⟩

/-- The ordered pair of a and b exists. -/
theorem pair (a b : M) : ∃ p, IsPair E p a b := by
  obtain ⟨s, hs⟩ := z.single a
  obtain ⟨d, hd⟩ := z.pairing a b
  obtain ⟨p, hp⟩ := z.pairing s d
  refine ⟨p, fun u ↦ (hp u).trans (or_congr ⟨?_, fun h ↦ ?_⟩ ⟨?_, fun h ↦ ?_⟩)⟩
  · rintro rfl
    exact hs
  · exact z.ext fun w ↦ (h w).trans (hs w).symm
  · rintro rfl
    exact hd
  · exact z.ext fun w ↦ (h w).trans (hd w).symm

/-- An ordered pair has one first and one second component. -/
theorem inj {p x y x' y' : M} (a : IsPair E p x y) (b : IsPair E p x' y') : x = x' ∧ y = y' := by
  obtain ⟨s, hs⟩ := z.single x
  obtain ⟨t, ht⟩ := z.pairing x y
  obtain ⟨t', ht'⟩ := z.pairing x' y'
  -- The set {x} is an element of p, and so it is equal to {x'} or to {x',y'}.
  obtain rfl : x' = x := by
    rcases (b s).mp ((a s).mpr (.inl hs)) with k | k
    · exact (hs x').mp ((k x').mpr rfl)
    exact (hs x').mp ((k x').mpr (.inl rfl))
  -- Now we compare {x,y} and {x,y'} with the elements of p.
  have u := (b t).mp ((a t).mpr (.inr ht))
  have v := (a t').mp ((b t').mpr (.inr ht'))
  have ty : E y t := (ht y).mpr (.inr rfl)
  have ty' : E y' t' := (ht' y').mpr (.inr rfl)
  refine ⟨rfl, ?_⟩
  rcases u with u | u
  · obtain rfl := (u y).mp ty
    rcases v with v | v
    · exact ((v y').mp ty').symm
    exact (or_self_iff.mp ((v y').mp ty')).symm
  rcases (u y).mp ty with rfl | e
  · exact (or_self_iff.mp ((ht y').mp ((u y').mpr (.inr rfl)))).symm
  exact e

/-- A function from a to b relates elements of a to elements of b only. -/
theorem function_mem {f a b x y : M} (h : IsFunction E f a b) (k : Rel E f x y) :
    E x a ∧ E y b := by
  obtain ⟨p, hp, pf⟩ := k
  obtain ⟨x', y', hx, hy, hp'⟩ := h.1 p pf
  obtain ⟨rfl, rfl⟩ := z.inj hp hp'
  exact ⟨hx, hy⟩

/-! ### Separation

The scheme of Separation is available for all definable predicates. It gives us products of sets,
and relations and functions which are described by a definable predicate.
-/

/-- (Separation) If P is definable, then the elements u of x with P(q,u) form a set. -/
theorem sep {P : (Fin m → M) → M → Prop}
    (h : Definable E (m + 1) fun v ↦ P (fun i ↦ v i.castSucc) (v (Fin.last m))) (x : M) :
    ∃ y, ∀ u, E u y ↔ E u x ∧ P q u := by
  obtain ⟨φ, h, -⟩ := h
  obtain ⟨y, hy⟩ := z.separation m φ q x
  exact ⟨y, fun u ↦ (hy u).trans (and_congr_right' (by
    simpa using h (Fin.snoc (α := fun _ ↦ M) q u)))⟩

/-- The set a × b exists. -/
theorem product (a b : M) : ∃ c, ∀ p, E p c ↔ ∃ x y, E x a ∧ E y b ∧ IsPair E p x y := by
  obtain ⟨s, hs⟩ := z.pairing a b
  obtain ⟨d, hd⟩ := z.union s
  obtain ⟨e, he⟩ := z.powerset d
  obtain ⟨f, hf⟩ := z.powerset e
  obtain ⟨c, hc⟩ := z.sep ![a, b] (P := fun q p ↦ ∃ x y, E x (q 0) ∧ E y (q 1) ∧ IsPair E p x y)
    (by one_formula [isPair _ _ _]) f
  refine ⟨c, fun p ↦ (hc p).trans (and_iff_right_of_imp ?_)⟩
  rintro ⟨x, y, hx, hy, h⟩
  have hx : E x d := (hd x).mpr ⟨a, (hs a).mpr (.inl rfl), hx⟩
  have hy : E y d := (hd y).mpr ⟨b, (hs b).mpr (.inr rfl), hy⟩
  refine (hf p).mpr fun u hu ↦ (he u).mpr fun w hw ↦ ?_
  rcases (h u).mp hu with k | k
  · exact (k w).mp hw ▸ hx
  rcases (k w).mp hw with rfl | rfl
  exacts [hx, hy]

/-- If P is definable, then the pairs (x,y) in a × b with P(q,x,y) form a set. -/
theorem graph {P : (Fin m → M) → M → M → Prop} (h : Definable E (m + 2) fun v ↦
      P (fun i ↦ v i.castSucc.castSucc) (v (Fin.last m).castSucc) (v (Fin.last (m + 1))))
    (a b : M) :
    ∃ r, (∀ p, E p r → ∃ x y, E x a ∧ E y b ∧ IsPair E p x y) ∧
      ∀ x y, Rel E r x y ↔ E x a ∧ E y b ∧ P q x y := by
  obtain ⟨c, hc⟩ := z.product a b
  obtain ⟨r, hr⟩ := z.sep q (P := fun q p ↦ ∃ x y, IsPair E p x y ∧ P q x y) (.ex (.ex (.and
    (isPair _ _ _) (by simpa using h.comp (Fin.snoc (α := fun _ ↦ Fin (m + 3))
      (Fin.snoc (α := fun _ ↦ Fin (m + 3)) (fun i ↦ i.castSucc.castSucc.castSucc)
        (Fin.last (m + 1)).castSucc) (Fin.last (m + 2))))))) c
  refine ⟨r, fun p hp ↦ (hc p).mp ((hr p).mp hp).1, fun x y ↦ ⟨?_, ?_⟩⟩
  · rintro ⟨p, hp, k⟩
    obtain ⟨m, x', y', hp', l⟩ := (hr p).mp k
    obtain ⟨x'', y'', hx, hy, hp''⟩ := (hc p).mp m
    obtain ⟨rfl, rfl⟩ := z.inj hp hp'
    obtain ⟨rfl, rfl⟩ := z.inj hp hp''
    exact ⟨hx, hy, l⟩
  rintro ⟨hx, hy, k⟩
  obtain ⟨p, hp⟩ := z.pair x y
  exact ⟨p, hp, (hr p).mpr ⟨(hc p).mpr ⟨x, y, hx, hy, hp⟩, x, y, hp, k⟩⟩

/-- A definable predicate which has exactly one value in b for every x ∈ a gives a function. -/
theorem function {P : (Fin m → M) → M → M → Prop} (h : Definable E (m + 2) fun v ↦
      P (fun i ↦ v i.castSucc.castSucc) (v (Fin.last m).castSucc) (v (Fin.last (m + 1)))) (a b : M)
    (f : ∀ x, E x a → ∃! y, E y b ∧ P q x y) :
    ∃ r, IsFunction E r a b ∧ ∀ x y, Rel E r x y ↔ E x a ∧ E y b ∧ P q x y := by
  obtain ⟨r, hr, k⟩ := z.graph q h a b
  exact ⟨r, ⟨hr, fun x hx ↦
    (existsUnique_congr fun y ↦ (k x y).trans (and_iff_right hx)).mpr (f x hx)⟩, k⟩

/-! ### Foundation and ordinals

By the axiom of Foundation every nonempty definable part of a set has a minimal element. This gives
us induction on ordinals, and hence any two ordinals are comparable. An ordinal has a least element
in every nonempty definable part, and so the two ways to compare sizes agree.
-/

/-- If P is definable and P(q,u) is true for some element u of x, then there is a minimal one. -/
theorem least {P : (Fin m → M) → M → Prop}
    (h : Definable E (m + 1) fun v ↦ P (fun i ↦ v i.castSucc) (v (Fin.last m))) (x : M)
    (ne : ∃ u, E u x ∧ P q u) : ∃ u, E u x ∧ P q u ∧ ∀ w, E w x → P q w → ¬E w u := by
  obtain ⟨y, hy⟩ := z.sep q h x
  obtain ⟨u, hu, k⟩ := z.foundation y (ne.imp fun u hu ↦ (hy u).mpr hu)
  exact ⟨u, ((hy u).mp hu).1, ((hy u).mp hu).2, fun w hw pw l ↦ k w l ((hy w).mpr ⟨hw, pw⟩)⟩

/-- There are no cycles of length 2. -/
theorem asymm {x y : M} (h : E x y) : ¬E y x := by
  intro g
  obtain ⟨s, hs⟩ := z.pairing x y
  obtain ⟨u, hu, k⟩ := z.foundation s ⟨x, (hs x).mpr (.inl rfl)⟩
  rcases (hs u).mp hu with rfl | rfl
  exacts [k y g ((hs y).mpr (.inr rfl)), k x h ((hs x).mpr (.inl rfl))]

/-- Induction on ordinals for definable predicates. -/
theorem induction {P : (Fin m → M) → M → Prop}
    (h : Definable E (m + 1) fun v ↦ P (fun i ↦ v i.castSucc) (v (Fin.last m)))
    (step : ∀ a, IsOrdinal E a → (∀ b, E b a → P q b) → P q a) (a : M) (ha : IsOrdinal E a) :
    P q a := by
  by_contra n
  by_cases k : ∃ u, E u a ∧ ¬P q u
  · obtain ⟨b, hb, pb, m⟩ := z.least q (P := fun q x ↦ ¬P q x) h.not a k
    exact pb (step b (ha.mem hb) fun c hc ↦ by_contra fun pc ↦ m c (ha.trans hc hb) pc hc)
  exact n (step a ha fun b hb ↦ by_contra fun pb ↦ k ⟨b, hb, pb⟩)

/-- Any two ordinals are comparable. -/
theorem trichotomy {a b : M} (ha : IsOrdinal E a) (hb : IsOrdinal E b) : E a b ∨ a = b ∨ E b a := by
  -- We use induction on a, and for fixed a induction on b. If neither is an element of the other,
  -- then they have the same elements.
  refine z.induction ![] (P := fun _ a ↦ ∀ b, IsOrdinal E b → E a b ∨ a = b ∨ E b a)
    (by one_formula) (fun a ha iha ↦ ?_) a ha b hb
  refine z.induction ![a] (P := fun q b ↦ E (q 0) b ∨ q 0 = b ∨ E b (q 0)) (by one_formula)
    fun b hb ihb ↦ ?_
  change E a b ∨ a = b ∨ E b a
  by_contra! n
  refine n.2.1 (z.ext fun u ↦ ⟨fun hu ↦ ?_, fun hu ↦ ?_⟩)
  · rcases iha u hu b hb with k | rfl | k
    exacts [k, (n.2.2 hu).elim, (n.2.2 (ha.trans k hu)).elim]
  rcases ihb u hu with k | k | k
  exacts [(n.1 (hb.trans k hu)).elim, (n.1 ((show a = u from k) ▸ hu)).elim, k]

/-- An injective function from x to i shows that x has size at most i. -/
theorem sizeAtMost_of_injects {x i : M} (h : Injects E x i) : SizeAtMost E i fun t ↦ E t x := by
  obtain ⟨f, hf, inj⟩ := h
  exact ⟨f, fun t ht ↦ (hf.2 t ht).exists.imp fun _ k ↦ ⟨(z.function_mem hf k).2, k⟩,
    fun j s t _ _ ↦ inj s t j⟩

/-- Let x have size at most i, where i is an ordinal. Then there is an injective function from x to
i: we take the least index of every element. -/
theorem injects_of_sizeAtMost {x i : M} (hi : IsOrdinal E i)
    (h : SizeAtMost E i fun t ↦ E t x) : Injects E x i := by
  obtain ⟨r, cov, one⟩ := h
  obtain ⟨f, hf, k⟩ := z.function ![r]
    (P := fun q t j ↦ Rel E (q 0) t j ∧ ∀ j', E j' j → ¬Rel E (q 0) t j')
    (by one_formula [rel _ _ _]) x i fun t ht ↦ by
      obtain ⟨u, hu, ru, m⟩ := z.least ![r, t] (P := fun q j ↦ Rel E (q 0) (q 1) j)
        (by one_formula [rel _ _ _]) i (cov t ht)
      refine ⟨u, ⟨hu, ru, fun j' h' h'' ↦ m j' (hi.trans h' hu) h'' h'⟩, fun v ⟨hv, rv, mv⟩ ↦ ?_⟩
      rcases z.trichotomy (hi.mem hv) (hi.mem hu) with l | l | l
      exacts [(m v hv rv l).elim, l, (mv u l ru).elim]
  refine ⟨f, hf, fun s t j hs ht ↦ ?_⟩
  obtain ⟨xs, -, rs, -⟩ := (k s j).mp hs
  obtain ⟨xt, -, rt, -⟩ := (k t j).mp ht
  exact one j s t xs xt rs rt

/-! ### Uncountable ordinals

We prove Cantor's theorem, and we show that there is a first uncountable ordinal if there is any.
-/

/-- (Cantor) The class of all subsets of w does not have size at most w. -/
theorem cantor (w : M) : ¬SizeAtMost E w fun s ↦ ∀ u, E u s → E u w := by
  rintro ⟨r, cov, one⟩
  -- Let d be the set of all indices j ∈ w which do not belong to the set with the index j.
  obtain ⟨d, hd⟩ := z.sep ![r, w] (P := fun q j ↦ ∃ s, (∀ u, E u s → E u (q 1)) ∧
    Rel E (q 0) s j ∧ ¬E j s) (by one_formula [rel _ _ _]) w
  have sub : ∀ u, E u d → E u w := fun u hu ↦ ((hd u).mp hu).1
  obtain ⟨j, hj, k⟩ := cov d sub
  have no : ¬E j d := fun m ↦
    let ⟨_, s, hs, l, n⟩ := (hd j).mp m
    n (one j d s sub hs k l ▸ m)
  exact no ((hd j).mpr ⟨hj, d, sub, k, no⟩)

/-- If some ordinal is not countable, then there is a first one. -/
theorem exists_isOmega1 {w a : M} (hw : IsOmega E w) (ha : IsOrdinal E a) (n : ¬Injects E a w) :
    ∃ b, IsOmega1 E b ∧ ¬Injects E b w := by
  by_cases h : ∃ x, E x a ∧ ¬Injects E x w
  · obtain ⟨b, hb, k, m⟩ := z.least ![w] (P := fun q x ↦ ¬Injects E x (q 0))
      (.not (injects _ _)) a h
    exact ⟨b, ⟨ha.mem hb, w, hw, k, fun x hx ↦ by_contra fun l ↦ m x (ha.trans hx hb) l hx⟩, k⟩
  exact ⟨a, ⟨ha, w, hw, n, fun x hx ↦ by_contra fun l ↦ h ⟨x, hx, l⟩⟩, n⟩

end ZFC

end NoAronszajn
