module

public import NoAronszajnTests.InsideModels

/-!
# Trees in an arbitrary model

The following hold in every model of `NoAronszajn.ZFC`, even one ill-founded from outside.

* Every node of a tree has a height (`height_exists`).
* For a cardinal `k`, a `k`-tree has a cofinal branch iff it has a chain of size at least `k`.
  The downward closure of such a chain meets every level (`branch_iff_chain`).
* There is a `k`-tree for every limit ordinal `k`, in particular for every regular cardinal
  (`ktree_exists`).
-/

@[expose] public section

set_option linter.unusedVariables false
universe u

namespace NoAronszajnTests

open NoAronszajn
section
variable {M : Type u} {E : M → M → Prop} (h : ZFC E)
include h

/-- A first-order relation between two sets is a set of pairs. -/
theorem exists_graph {G : ∀ M : Type u, (M → M → Prop) → M → M → M → M → M → Prop}
    (hG : IsFirstOrder (n := 5) (fun M E v ↦ G M E (v 0) (v 1) (v 2) (v 3) (v 4)))
    (r s t a b : M) :
    ∃ f, (∀ q, E q f → ∃ x y, E x a ∧ E y b ∧ IsPair E q x y) ∧
      ∀ x y, Rel E f x y ↔ E x a ∧ E y b ∧ G M E r s t x y := by
  obtain ⟨c, hc⟩ := product_exists h a b
  have hP : IsFirstOrder.{u} (n := 4) (fun M E v ↦ ∃ x y, IsPair E (v 3) x y ∧
      G M E (v 0) (v 1) (v 2) x y) :=
    IsFirstOrder.ex
        (IsFirstOrder.ex (IsFirstOrder.and (d_isPair _ _ _) (hG.subst ![0, 1, 2, 4, 5])))
  obtain ⟨f, hf⟩ := sep3 h (P := fun M E r s t q ↦ ∃ x y, IsPair E q x y ∧ G M E r s t x y) hP r s
      t c
  refine ⟨f, fun q hq ↦ (hc q).1 ((hf q).1 hq).1, fun x y ↦ ⟨?_, ?_⟩⟩
  · rintro ⟨q, hq, hqf⟩
    obtain ⟨hqc, x', y', hq', hG'⟩ := (hf q).1 hqf
    obtain ⟨rfl, rfl⟩ := pair_inj h hq hq'
    obtain ⟨x', y', hx, hy, hq'⟩ := (hc q).1 hqc
    obtain ⟨rfl, rfl⟩ := pair_inj h hq hq'
    exact ⟨hx, hy, hG'⟩
  · rintro ⟨hx, hy, hG'⟩
    obtain ⟨q, hq⟩ := pair_exists h x y
    exact ⟨q, hq, (hf q).2 ⟨(hc q).2 ⟨x, y, hx, hy, hq⟩, x, y, hq, hG'⟩⟩

variable {T R : M}

/-- If `f` is the isomorphism of the predecessors of `t` with `b`, then every predecessor `x` of `t`
has height `f(x)`. -/
theorem height_below (hT : IsTree E T R) {t b p f x c : M} (ht : E t T) (hb : IsOrdinal E b)
    (hp : ∀ x, E x p ↔ E x T ∧ Rel E R x t) (hf : IsBijection E f p b)
    (hi : ∀ x y b c, Rel E f x b → Rel E f y c → (Rel E R x y ↔ E b c)) (hx : Rel E f x c) :
    HasHeight E T R x c := by
  obtain ⟨hxp, hcb⟩ := fun_dom h hf.1 hx
  obtain ⟨hxT, hxt⟩ := (hp x).1 hxp
  obtain ⟨p', hp'⟩ := sep3 h (P := fun M E R x _ z ↦ Rel E R z x) (by define) R x x T
  obtain ⟨f', hf'1, hf'2⟩ := exists_graph h (G := fun M E f _ _ z w ↦ Rel E f z w) (by define) f f
      f p' c
  have hsub : ∀ z, E z p' → E z p := fun z hz ↦
    (hp z).2 ⟨((hp' z).1 hz).1, hT.transitive z x t ((hp' z).1 hz).1 hxT ht ((hp' z).1 hz).2 hxt⟩
  refine ⟨ord_mem hb hcb, p', f', hp', ⟨⟨hf'1, fun z hz ↦ ?_⟩, fun w hw ↦ ?_⟩, ?_⟩
  · obtain ⟨w, hw, _⟩ := hf.1.2 z (hsub z hz)
    exact ⟨w, (hf'2 z w).2 ⟨hz, (hi _ _ _ _ hw hx).1 ((hp' z).1 hz).2, hw⟩,
      fun w' hw' ↦ fun_unique h hf.1 ((hf'2 z w').1 hw').2.2 hw⟩
  · obtain ⟨z, hz, hz'⟩ := hf.2 w (hb.1 c hcb w hw)
    exact ⟨z, (hf'2 z w).2 ⟨(hp' z).2 ⟨((hp z).1 (fun_dom h hf.1 hz).1).1, (hi _ _ _ _ hz hx).2 hw⟩,
        hw, hz⟩,
      fun z' hz2 ↦ hz' z' ((hf'2 z' w).1 hz2).2.2⟩
  · intro y z b' c' hy hz
    exact hi _ _ _ _ ((hf'2 _ _).1 hy).2.2 ((hf'2 _ _).1 hz).2.2

/-- Heights increase along the tree order. -/
theorem height_lt (hT : IsTree E T R) {x t a b : M} (hx : E x T) (ht : E t T) (hxt : Rel E R x t)
    (ha : HasHeight E T R x a) (hb : HasHeight E T R t b) : E a b := by
  obtain ⟨hbo, p, f, hp, hf, hi⟩ := hb
  obtain ⟨c, hc, _⟩ := hf.1.2 x ((hp x).2 ⟨hx, hxt⟩)
  rw [height_unique h ha (height_below h hT ht hbo hp hf hi hc)]
  exact (fun_dom h hf.1 hc).2

/-- Below a node of height `b` there is a node of every height `a ∈ b`. -/
theorem height_surj (hT : IsTree E T R) {t a b : M} (ht : E t T) (hb : HasHeight E T R t b)
    (hab : E a b) :
    ∃ x, E x T ∧ Rel E R x t ∧ HasHeight E T R x a := by
  obtain ⟨hbo, p, f, hp, hf, hi⟩ := hb
  obtain ⟨x, hx, _⟩ := hf.2 a hab
  have := (hp x).1 (fun_dom h hf.1 hx).1
  exact ⟨x, this.1, this.2, height_below h hT ht hbo hp hf hi hx⟩

/-- Every node of a tree has a height, in every model. -/
theorem height_exists (hT : IsTree E T R) : ∀ t, E t T → ∃ a, HasHeight E T R t a := by
  -- it is enough to treat a node all of whose predecessors have a height
  have step : ∀ t, E t T → (∀ x, E x T → Rel E R x t → ∃ a, HasHeight E T R x a) →
      ∃ a, HasHeight E T R t a := by
    intro t ht hlow
    obtain ⟨p, hp⟩ := sep3 h (P := fun M E R t _ z ↦ Rel E R z t) (by define) R t t T
    obtain ⟨A, hA⟩ := rep2 h (P := fun M E T R x a ↦ HasHeight E T R x a) (by define) T R p
      (fun x hx ↦ by
        obtain ⟨a, ha⟩ := hlow x ((hp x).1 hx).1 ((hp x).1 hx).2
        exact ⟨a, ha, fun b hb ↦ height_unique h hb ha⟩)
    have hAo : IsOrdinal E A := by
      refine ⟨fun a ha b hb ↦ ?_, fun a ha ↦ ?_⟩
      · obtain ⟨x, hx, hxa⟩ := (hA a).1 ha
        obtain ⟨y, hy, hyx, hyb⟩ := height_surj h hT ((hp x).1 hx).1 hxa hb
        exact (hA b).2
            ⟨y, (hp y).2 ⟨hy, hT.transitive _ _ _ hy ((hp x).1 hx).1 ht hyx ((hp x).1 hx).2⟩, hyb⟩
      · obtain ⟨x, hx, hxa⟩ := (hA a).1 ha
        exact hxa.1.1
    obtain ⟨f, hf1, hf2⟩ := exists_graph h (G := fun M E T R _ x a ↦ HasHeight E T R x a)
        (by define) T R R p A
    have hiso : ∀ x y b c, Rel E f x b → Rel E f y c → (Rel E R x y ↔ E b c) := by
      intro x y b c hx hy
      obtain ⟨hxp, _, hxb⟩ := (hf2 _ _).1 hx
      obtain ⟨hyp, _, hyc⟩ := (hf2 _ _).1 hy
      have hx' := (hp x).1 hxp
      have hy' := (hp y).1 hyp
      refine ⟨fun hxy ↦ height_lt h hT hx'.1 hy'.1 hxy hxb hyc, fun hbc ↦ ?_⟩
      rcases hT.linear t x y ht hx'.1 hy'.1 hx'.2 hy'.2 with e | e | e
      · exact e
      · subst e; rw [height_unique h hxb hyc] at hbc; exact absurd hbc (irrefl h c)
      · exact absurd (hyc.1.1 b hbc c (height_lt h hT hy'.1 hx'.1 e hyc hxb)) (irrefl h c)
    refine ⟨A, hAo, p, f, hp, ⟨⟨hf1, fun x hx ↦ ?_⟩, fun a ha ↦ ?_⟩, hiso⟩
    · obtain ⟨a, ha⟩ := hlow x ((hp x).1 hx).1 ((hp x).1 hx).2
      exact ⟨a, (hf2 x a).2 ⟨hx, (hA a).2 ⟨x, hx, ha⟩, ha⟩, fun b hb ↦
          height_unique h ((hf2 x b).1 hb).2.2 ha⟩
    · obtain ⟨x, hx, hxa⟩ := (hA a).1 ha
      have h1 : Rel E f x a := (hf2 x a).2 ⟨hx, ha, hxa⟩
      refine ⟨x, h1, fun y hy ↦ ?_⟩
      have hx' := (hp x).1 hx
      have hy' := (hp y).1 ((hf2 y a).1 hy).1
      rcases hT.linear t x y ht hx'.1 hy'.1 hx'.2 hy'.2 with e | e | e
      · exact absurd ((hiso _ _ _ _ h1 hy).1 e) (irrefl h a)
      · exact e.symm
      · exact absurd ((hiso _ _ _ _ hy h1).1 e) (irrefl h a)
  intro t ht
  by_contra hcon
  obtain ⟨S, hS⟩ := sep3 h (P := fun M E T R t x ↦ Rel E R x t ∧ ¬ ∃ a, HasHeight E T R x a)
      (by define) T R t T
  by_cases hne : ∃ x, E x S
  · obtain ⟨m, hm, hmin⟩ := hT.least t S ht hne (fun x hx ↦ ⟨((hS x).1 hx).1, ((hS x).1 hx).2.1⟩)
    obtain ⟨hmT, hmt, hmh⟩ := (hS m).1 hm
    refine hmh (step m hmT fun x hx hxm ↦ ?_)
    by_contra hxh
    exact hmin x ((hS x).2 ⟨hx, hT.transitive _ _ _ hx hmT ht hxm hmt, hxh⟩) hxm
  · refine hcon (step t ht fun x hx hxt ↦ ?_)
    by_contra hxh
    exact hne ⟨x, (hS x).2 ⟨hx, hxt, hxh⟩⟩

/-- A `k`-tree has a cofinal branch if and only if it has a chain of size at least `k`, for every
cardinal `k` of every model. -/
theorem branch_iff_chain {k : M} (hk : IsCardinal E k) (hT : IsKTree E k T R) :
    (∃ B, IsCofinalBranch E k T R B) ↔
    ∃ C, (∀ x, E x C → E x T) ∧ (∀ x y, E x C → E y C → Rel E R x y ∨ x = y ∨ Rel E R y x) ∧
        Injects E k C := by
  obtain ⟨hT, hht, _⟩ := hT
  -- two nodes of the same height in a chain are equal
  have same : ∀ x y a, E x T → E y T → (Rel E R x y ∨ x = y ∨ Rel E R y x) →
      HasHeight E T R x a → HasHeight E T R y a → x = y := by
    intro x y a hx hy hc hxa hya
    rcases hc with e | e | e
    · exact absurd (height_lt h hT hx hy e hxa hya) (irrefl h a)
    · exact e
    · exact absurd (height_lt h hT hy hx e hya hxa) (irrefl h a)
  constructor
  · rintro ⟨B, h1, h2, h3⟩
    refine ⟨B, h1, h2, ?_⟩
    obtain ⟨f, hf1, hf2⟩ := exists_graph h (G := fun M E T R _ a t ↦ HasHeight E T R t a)
        (by define) T R R k B
    refine ⟨f, ⟨hf1, fun a ha ↦ ?_⟩, fun a b t hat hbt ↦
      height_unique h ((hf2 _ _).1 hat).2.2 ((hf2 _ _).1 hbt).2.2⟩
    obtain ⟨t, ht, hta⟩ := h3 a ha
    refine ⟨t, (hf2 _ _).2 ⟨ha, ht, hta⟩, fun s hs ↦ ?_⟩
    obtain ⟨_, hsB, hsa⟩ := (hf2 _ _).1 hs
    exact same s t a (h1 s hsB) (h1 t ht) (h2 s t hsB ht) hsa hta
  · rintro ⟨C, h1, h2, g, hg, hginj⟩
    obtain ⟨B, hB⟩ := sep3 h (P := fun M E R C _ x ↦ ∃ c, E c C ∧ (Rel E R x c ∨ x = c))
        (by define) R C C T
    refine ⟨B, fun x hx ↦ ((hB x).1 hx).1, fun x y hx hy ↦ ?_, fun a ha ↦ ?_⟩
    · obtain ⟨hxT, c, hc, hxc⟩ := (hB x).1 hx
      obtain ⟨hyT, d, hd, hyd⟩ := (hB y).1 hy
      have key : ∀ m, E m T → (Rel E R x m ∨ x = m) → (Rel E R y m ∨ y = m) →
          Rel E R x y ∨ x = y ∨ Rel E R y x := by
        rintro m hm (hx | rfl) (hy | rfl)
        · exact hT.linear m x y hm hxT hyT hx hy
        · exact Or.inl hx
        · exact Or.inr (Or.inr hy)
        · exact Or.inr (Or.inl rfl)
      rcases h2 c d hc hd with e | rfl | e
      · refine key d (h1 d hd) (Or.inl ?_) hyd
        rcases hxc with e' | rfl
        · exact hT.transitive _ _ _ hxT (h1 c hc) (h1 d hd) e' e
        · exact e
      · exact key c (h1 c hc) hxc hyd
      · refine key c (h1 c hc) hxc (Or.inl ?_)
        rcases hyd with e' | rfl
        · exact hT.transitive _ _ _ hyT (h1 d hd) (h1 c hc) e' e
        · exact e
    · have hao : IsOrdinal E a := ord_mem hk.1 ha
      have : ∃ c d, E c C ∧ HasHeight E T R c d ∧ (E a d ∨ a = d) := by
        by_contra hcon
        push Not at hcon
        -- then all heights on `C` are in `a`, and `k` injects into `a`
        have hlow : ∀ c, E c C → ∃ d, HasHeight E T R c d ∧ E d a := by
          intro c hc
          obtain ⟨d, _, hd⟩ := hht c (h1 c hc)
          refine ⟨d, hd, ?_⟩
          rcases ord_total h hao hd.1 with e | e | e
          · exact absurd e (hcon c d hc hd).1
          · exact absurd e (hcon c d hc hd).2
          · exact e
        obtain ⟨f, hf1, hf2⟩ := exists_graph h
          (G := fun M E T R g x y ↦ ∃ c, Rel E g x c ∧ HasHeight E T R c y) (by define) T R g k a
        refine hk.2 a ha ⟨f, ⟨hf1, fun x hx ↦ ?_⟩, fun x y z hxz hyz ↦ ?_⟩
        · obtain ⟨c, hc, _⟩ := hg.2 x hx
          obtain ⟨d, hd, hda⟩ := hlow c (fun_dom h hg hc).2
          refine ⟨d, (hf2 _ _).2 ⟨hx, hda, c, hc, hd⟩, fun d' hd' ↦ ?_⟩
          obtain ⟨_, _, c', hc', hd'⟩ := (hf2 _ _).1 hd'
          rw [fun_unique h hg hc' hc] at hd'
          exact height_unique h hd' hd
        · obtain ⟨_, _, c, hc, hcz⟩ := (hf2 _ _).1 hxz
          obtain ⟨_, _, d, hd, hdz⟩ := (hf2 _ _).1 hyz
          have hcC := (fun_dom h hg hc).2
          have hdC := (fun_dom h hg hd).2
          rw [same c d z (h1 c hcC) (h1 d hdC) (h2 c d hcC hdC) hcz hdz] at hc
          exact hginj _ _ _ hc hd
      obtain ⟨c, d, hc, hcd, e | rfl⟩ := this
      · obtain ⟨x, hxT, hxc, hxa⟩ := height_surj h hT (h1 c hc) hcd e
        exact ⟨x, (hB x).2 ⟨hxT, c, hc, Or.inl hxc⟩, hxa⟩
      · exact ⟨c, (hB c).2 ⟨h1 c hc, c, hc, Or.inr rfl⟩, hcd⟩

/-- `k`-trees exist for every limit ordinal `k` (for instance every regular cardinal) of every
model: `k` itself, ordered by `∈`. It has a cofinal branch. -/
theorem ktree_exists {k : M} (hk : IsLimit E k) :
    ∃ R, IsKTree E k k R ∧ IsCofinalBranch E k k R k := by
  obtain ⟨R, _, hR⟩ := exists_graph h (G := fun M E _ _ _ x y ↦ E x y) (by define) k k k k k
  have hko := hk.1
  have hT : IsTree E k R := by
    refine ⟨fun x _ hx ↦ irrefl h x ((hR _ _).1 hx).2.2, fun x y z hx hy hz hxy hyz ↦ ?_,
      fun t x y ht hx hy _ _ ↦ ?_, fun t s ht hs hsub ↦ ?_⟩
    · exact (hR _ _).2 ⟨hx, hz, hko.2 z hz y ((hR _ _).1 hyz).2.2 x ((hR _ _).1 hxy).2.2⟩
    · rcases ord_linear h hko x y hx hy with e | e | e
      · exact Or.inl ((hR _ _).2 ⟨hx, hy, e⟩)
      · exact Or.inr (Or.inl e)
      · exact Or.inr (Or.inr ((hR _ _).2 ⟨hy, hx, e⟩))
    · obtain ⟨m, hm, hmin⟩ := h.foundation s hs
      exact ⟨m, hm, fun y hy hym ↦ hmin y ((hR _ _).1 hym).2.2 hy⟩
  have hself : ∀ x, E x k → HasHeight E k R x x := by
    intro x hx
    obtain ⟨f, hf1, hf2⟩ := exists_graph h (G := fun M E _ _ _ x y ↦ x = y) (by define) k k k x x
    refine ⟨ord_mem hko hx, x, f, fun z ↦
        ⟨fun hz ↦ ⟨hko.1 x hx z hz, (hR _ _).2 ⟨hko.1 x hx z hz, hx, hz⟩⟩,
      fun hz ↦ ((hR _ _).1 hz.2).2.2⟩, ⟨⟨hf1, fun z hz ↦ ⟨z, (hf2 _ _).2 ⟨hz, hz, rfl⟩,
      fun w hw ↦ ((hf2 _ _).1 hw).2.2.symm⟩⟩, fun z hz ↦ ⟨z, (hf2 _ _).2 ⟨hz, hz, rfl⟩,
      fun w hw ↦ ((hf2 _ _).1 hw).2.2⟩⟩, fun a b c d hac hbd ↦ ?_⟩
    obtain ⟨ha, _, rfl⟩ := (hf2 _ _).1 hac
    obtain ⟨hb, _, rfl⟩ := (hf2 _ _).1 hbd
    exact ⟨fun hab ↦ ((hR _ _).1 hab).2.2, fun hab ↦
        (hR _ _).2 ⟨hko.1 x hx a ha, hko.1 x hx b hb, hab⟩⟩
  refine ⟨R, ⟨hT, fun t ht ↦ ⟨t, ht, hself t ht⟩, fun a ha ↦ ?_⟩, fun x hx ↦ hx, fun x y hx hy ↦
      ?_,
    fun a ha ↦ ⟨a, ha, hself a ha⟩⟩
  · obtain ⟨l, hl⟩ := singleton h a
    refine ⟨l, fun t ↦ (hl t).trans ⟨?_, fun ht ↦ height_unique h (hself t ht.1) ht.2⟩,
        ⟨a, (hl a).2 rfl⟩, ?_⟩
    · rintro rfl; exact ⟨ha, hself t ha⟩
    · obtain ⟨x0, hx0⟩ := hk.2.1
      obtain ⟨b, hb, hxb⟩ := hk.2.2 x0 hx0
      obtain ⟨f, hf1, hf2⟩ := exists_graph h (G := fun M E x0 _ _ x y ↦ y = x0) (by define) x0 x0
          x0 l b
      refine ⟨b, hb, f,
          ⟨hf1, fun x hx ↦ ⟨x0, (hf2 _ _).2 ⟨hx, hxb, rfl⟩, fun y hy ↦ ((hf2 _ _).1 hy).2.2⟩⟩, ?_⟩
      intro x y z hx hy
      rw [(hl x).1 ((hf2 _ _).1 hx).1, (hl y).1 ((hf2 _ _).1 hy).1]
  · rcases ord_linear h hko x y hx hy with e | e | e
    · exact Or.inl ((hR _ _).2 ⟨hx, hy, e⟩)
    · exact Or.inr (Or.inl e)
    · exact Or.inr (Or.inr ((hR _ _).2 ⟨hy, hx, e⟩))

end

end NoAronszajnTests
