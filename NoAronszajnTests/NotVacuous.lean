module

public import NoAronszajnTests.TreesInModels

/-!
# The conclusion is never vacuous

`never_vacuous`: every model of `NoAronszajn.ZFC` has an ω₁ and a regular cardinal above it. So the
conclusion of the main theorem always speaks about some regular cardinal. The proof uses Choice,
Replacement, Power set and Infinity exactly in the form in which `NoAronszajn.ZFC` states them.
-/

@[expose] public section

set_option linter.unusedVariables false
universe u

namespace NoAronszajnTests

open NoAronszajn
section
variable {M : Type u} {E : M → M → Prop} (h : ZFC E)
include h

/-- Choice for a first-order family of non-empty subsets of a set `y`. -/
theorem choice_fun {G : ∀ M : Type u, (M → M → Prop) → M → M → M → M → M → Prop}
    (hG : IsFirstOrder (n := 5) (fun M E v ↦ G M E (v 0) (v 1) (v 2) (v 3) (v 4))) (r s t x y : M)
    (hne : ∀ u, E u x → ∃ v, E v y ∧ G M E r s t u v) :
    ∃ f, IsFunction E f x y ∧ ∀ u v, Rel E f u v → G M E r s t u v := by
  obtain ⟨g, hg1, hg2⟩ := exists_graph h hG r s t x y
  obtain ⟨S, hS⟩ := rep2 h (P := fun M E g _ u w ↦ ∀ q, E q w ↔ E q g ∧ ∃ v, IsPair E q u v)
      (by define) g g x
    (fun u hu ↦ by
      obtain ⟨w, hw⟩ := sep3 h (P := fun M E u _ _ q ↦ ∃ v, IsPair E q u v) (by define) u u u g
      exact ⟨w, hw, fun w' hw' ↦ h.extensionality _ _ fun z ↦ (hw' z).trans (hw z).symm⟩)
  obtain ⟨c, hc⟩ := h.choice S
    (fun w hw ↦ by
      obtain ⟨u, hu, hwu⟩ := (hS w).1 hw
      obtain ⟨v, hv, hGv⟩ := hne u hu
      obtain ⟨q, hq, hqg⟩ := (hg2 u v).2 ⟨hu, hv, hGv⟩
      exact ⟨q, (hwu q).2 ⟨hqg, v, hq⟩⟩)
    (fun w w' hw hw' ⟨q, hq, hq'⟩ ↦ by
      obtain ⟨u, hu, hwu⟩ := (hS w).1 hw
      obtain ⟨u', hu', hwu'⟩ := (hS w').1 hw'
      obtain ⟨_, v, hv⟩ := (hwu q).1 hq
      obtain ⟨_, v', hv'⟩ := (hwu' q).1 hq'
      obtain ⟨rfl, _⟩ := pair_inj h hv hv'
      exact h.extensionality _ _ fun z ↦ (hwu z).trans (hwu' z).symm)
  obtain ⟨f, hf⟩ := sep3 h (P := fun M E c _ _ q ↦ E q c) (by define) c c c g
  refine ⟨f, ⟨fun q hq ↦ hg1 q ((hf q).1 hq).1, fun u hu ↦ ?_⟩, fun u v huv ↦ ?_⟩
  · obtain ⟨w, hw⟩ := sep3 h (P := fun M E u _ _ q ↦ ∃ v, IsPair E q u v) (by define) u u u g
    obtain ⟨q, ⟨hqc, hqw⟩, hun⟩ := hc w ((hS w).2 ⟨u, hu, hw⟩)
    obtain ⟨hqg, v, hqv⟩ := (hw q).1 hqw
    refine ⟨v, ⟨q, hqv, (hf q).2 ⟨hqg, hqc⟩⟩, ?_⟩
    rintro v' ⟨q', hq', hqf'⟩
    have := hun q' ⟨((hf q').1 hqf').2, (hw q').2 ⟨((hf q').1 hqf').1, v', hq'⟩⟩
    subst this
    exact (pair_inj h hq' hqv).2
  · obtain ⟨q, hq, hqf⟩ := huv
    exact ((hg2 u v).1 ⟨q, hq, ((hf q).1 hqf).1⟩).2.2

/-- A functional and injective first-order relation gives `Injects`. -/
theorem injects_of {G : ∀ M : Type u, (M → M → Prop) → M → M → M → M → M → Prop}
    (hG : IsFirstOrder (n := 5) (fun M E v ↦ G M E (v 0) (v 1) (v 2) (v 3) (v 4))) (r s t a b : M)
    (ex : ∀ x, E x a → ∃ y, E y b ∧ G M E r s t x y)
    (un : ∀ x y y', E x a → G M E r s t x y → G M E r s t x y' → y = y')
    (inj : ∀ x x' y, E x a → E x' a → E y b → G M E r s t x y → G M E r s t x' y → x = x') :
        Injects E a b := by
  obtain ⟨f, hf1, hf2⟩ := exists_graph h hG r s t a b
  refine ⟨f, ⟨hf1, fun x hx ↦ ?_⟩, fun x x' y hx hx' ↦ ?_⟩
  · obtain ⟨y, hy, hG'⟩ := ex x hx
    exact ⟨y, (hf2 _ _).2 ⟨hx, hy, hG'⟩, fun y' hy' ↦ un x _ _ hx ((hf2 _ _).1 hy').2.2 hG'⟩
  · obtain ⟨h1, h2, h3⟩ := (hf2 _ _).1 hx
    obtain ⟨h1', _, h3'⟩ := (hf2 _ _).1 hx'
    exact inj _ _ _ h1 h1' h2 h3 h3'

theorem injects_mono {a b X : M} (hba : ∀ z, E z b → E z a) : Injects E a X → Injects E b X := by
  rintro ⟨f, hf, hinj⟩
  exact injects_of h (G := fun M E f _ _ x y ↦ Rel E f x y) (by define) f f f b X
    (fun x hx ↦ by obtain ⟨y, hy, _⟩ := hf.2 x (hba x hx); exact ⟨y, (fun_dom h hf hy).2, hy⟩)
    (fun x y y' _ h1 h2 ↦ fun_unique h hf h1 h2) (fun x x' y _ _ _ h1 h2 ↦ hinj _ _ _ h1 h2)

/-- Hartogs: the ordinals that inject into `X` form a set, which is an ordinal. -/
theorem hartogs (X : M) : ∃ H, IsOrdinal E H ∧ ∀ a, E a H ↔ IsOrdinal E a ∧ Injects E a X := by
  obtain ⟨T, hT⟩ := succ_exists h X
  obtain ⟨TT, hTT⟩ := product_exists h T T
  obtain ⟨Q, hQ⟩ := h.powerset TT
  have hXX := irrefl h X
  obtain ⟨S, hS⟩ :=
      rep2 h (P := fun M E T X R a ↦ HasHeight E T R X a ∨ ((¬ ∃ b, HasHeight E T R X b) ∧ a = X))
    (by define) T X Q (fun R hR ↦ by
      by_cases hc : ∃ b, HasHeight E T R X b
      · obtain ⟨b, hb⟩ := hc
        refine ⟨b, Or.inl hb, ?_⟩
        rintro c (hc | ⟨hc, _⟩)
        · exact height_unique h hc hb
        · exact absurd ⟨b, hb⟩ hc
      · refine ⟨X, Or.inr ⟨hc, rfl⟩, ?_⟩
        rintro c (hc' | ⟨_, hc'⟩)
        · exact absurd ⟨c, hc'⟩ hc
        · exact hc')
  have cover : ∀ a, IsOrdinal E a → Injects E a X → E a S := by
    rintro a ha ⟨f, hf, hinj⟩
    obtain ⟨R, hR1, hR2⟩ := exists_graph h (G := fun M E f X a u v ↦
      ∃ x, E x a ∧ Rel E f x u ∧ (v = X ∨ ∃ y, E y a ∧ Rel E f y v ∧ E x y)) (by define) f X a T T
    have hRQ : E R Q := (hQ R).2 fun q hq ↦ (hTT q).2 (hR1 q hq)
    refine (hS a).2 ⟨R, hRQ, Or.inl ⟨ha, ?_⟩⟩
    obtain ⟨p, hp⟩ := sep3 h (P := fun M E R X _ z ↦ Rel E R z X) (by define) R X X T
    obtain ⟨g, hg1, hg2⟩ := exists_graph h (G := fun M E f _ _ u x ↦ Rel E f x u) (by define) f f f
        p a
    have hfT : ∀ x u, Rel E f x u → E u T := fun x u hxu ↦ (hT u).2 (Or.inl (fun_dom h hf hxu).2)
    have hpf : ∀ u, E u p ↔ ∃ x, Rel E f x u := by
      intro u
      rw [hp u]
      constructor
      · rintro ⟨_, hu⟩
        obtain ⟨_, _, x, _, hx, _⟩ := (hR2 _ _).1 hu
        exact ⟨x, hx⟩
      · rintro ⟨x, hx⟩
        exact ⟨hfT x u hx, (hR2 _ _).2 ⟨hfT x u hx, (hT X).2 (Or.inr rfl), x, (fun_dom h hf hx).1,
            hx, Or.inl rfl⟩⟩
    refine ⟨p, g, hp, ⟨⟨hg1, fun u hu ↦ ?_⟩, fun x hx ↦ ?_⟩, ?_⟩
    · obtain ⟨x, hx⟩ := (hpf u).1 hu
      exact ⟨x, (hg2 _ _).2 ⟨hu, (fun_dom h hf hx).1, hx⟩, fun y hy ↦
          hinj _ _ _ ((hg2 _ _).1 hy).2.2 hx⟩
    · obtain ⟨u, hu, _⟩ := hf.2 x hx
      exact ⟨u, (hg2 _ _).2 ⟨(hpf u).2 ⟨x, hu⟩, hx, hu⟩, fun v hv ↦
          fun_unique h hf ((hg2 _ _).1 hv).2.2 hu⟩
    · intro u v x y hux hvy
      have hxu := ((hg2 _ _).1 hux).2.2
      have hyv := ((hg2 _ _).1 hvy).2.2
      constructor
      · intro huv
        obtain ⟨_, _, x', _, hx', e⟩ := (hR2 _ _).1 huv
        obtain rfl := hinj _ _ _ hx' hxu
        rcases e with rfl | ⟨y', _, hy', hxy⟩
        · exact absurd (fun_dom h hf hyv).2 hXX
        · obtain rfl := hinj _ _ _ hy' hyv
          exact hxy
      · intro hxy
        exact (hR2 _ _).2 ⟨hfT _ _ hxu, hfT _ _ hyv, x, (fun_dom h hf hxu).1, hxu,
          Or.inr ⟨y, (fun_dom h hf hyv).1, hyv, hxy⟩⟩
  obtain ⟨H, hH⟩ := sep3 h (P := fun M E X _ _ a ↦ IsOrdinal E a ∧ Injects E a X) (by define) X X X
      S
  have hH' : ∀ a, E a H ↔ IsOrdinal E a ∧ Injects E a X := fun a ↦
    (hH a).trans ⟨fun x ↦ x.2, fun x ↦ ⟨cover a x.1 x.2, x⟩⟩
  refine ⟨H, ⟨fun a ha b hb ↦ ?_, fun a ha ↦ ((hH' a).1 ha).1.1⟩, hH'⟩
  obtain ⟨ha1, ha2⟩ := (hH' a).1 ha
  exact (hH' b).2 ⟨ord_mem ha1 hb, injects_mono h (fun z hz ↦ ha1.1 b hb z hz) ha2⟩

/-- `ω₁` exists in every model. -/
theorem omega1_exists : ∃ a, IsOmega1 E a := by
  obtain ⟨w, hw⟩ := omega_exists h
  obtain ⟨H, hH, hH'⟩ := hartogs h w
  exact ⟨H, hH, w, hw, fun hc ↦ irrefl h H ((hH' H).2 ⟨hH, hc⟩), fun x hx ↦ ((hH' x).1 hx).2⟩

theorem no_two_cycle {x y : M} (hxy : E x y) (hyx : E y x) : False := by
  obtain ⟨s, hs⟩ := h.pairing x y
  obtain ⟨m, hm, hmin⟩ := h.foundation s ⟨x, (hs x).2 (Or.inl rfl)⟩
  rcases (hs m).1 hm with rfl | rfl
  · exact hmin y hyx ((hs y).2 (Or.inr rfl))
  · exact hmin x hxy ((hs x).2 (Or.inl rfl))

omit h in
theorem succ_ord {x s : M} (hx : IsOrdinal E x) (hs : ∀ z, E z s ↔ E z x ∨ z = x) :
    IsOrdinal E s := by
  refine ⟨fun y hy z hz ↦ ?_, fun y hy ↦ ?_⟩
  · rcases (hs y).1 hy with hy | rfl
    · exact (hs z).2 (Or.inl (hx.1 y hy z hz))
    · exact (hs z).2 (Or.inl hz)
  · rcases (hs y).1 hy with hy | rfl
    · exact hx.2 y hy
    · exact hx.1

theorem limit_succ {l x s : M} (hl : IsLimit E l) (hx : E x l) (hs : ∀ z, E z s ↔ E z x ∨ z = x) :
    E s l := by
  obtain ⟨y, hy, hxy⟩ := hl.2.2 x hx
  have hyo := ord_mem hl.1 hy
  rcases ord_total h (succ_ord (ord_mem hl.1 hx) hs) hyo with e | rfl | e
  · exact hl.1.1 y hy s e
  · exact hy
  · rcases (hs y).1 e with e | rfl
    · exact (no_two_cycle h e hxy).elim
    · exact absurd hxy (irrefl h _)

end

/-- `C` codes the pair `(a,S)`: `C = {(0,a)} ∪ {(n+1,b) : (n,b) ∈ S}` (`e` is the empty set) -/
def Code {M : Type u} (E : M → M → Prop) (e a S C : M) : Prop :=
  ∀ q, E q C ↔ IsPair E q e a ∨ ∃ n m b, (∀ z, E z m ↔ E z n ∨ z = n) ∧ Rel E S n b ∧ IsPair E q m b

theorem d_code {n : ℕ} (i j k l : Fin n) :
    IsFirstOrder.{u} (fun M E v ↦ Code E (v i) (v j) (v k) (v l)) := by
  unfold Code; define
macro_rules | `(tactic| def_step) => `(tactic| exact d_code _ _ _ _)

section
variable {M : Type u} {E : M → M → Prop} (h : ZFC E)
include h

/-- Regular cardinals exist above every ordinal, in every model. -/
theorem regular_exists {o z0 : M} (ho : IsOrdinal E o) (hz0 : E z0 o) :
    ∃ k, E o k ∧ NoAronszajn.IsRegular E k := by
  obtain ⟨w, hw⟩ := omega_exists h
  obtain ⟨e, he⟩ : ∃ e, ∀ z, ¬ E z e := by
    obtain ⟨_, ⟨e, _, he⟩, _⟩ := h.infinity; exact ⟨e, he⟩
  have heo : IsOrdinal E e := ⟨fun x hx ↦ absurd hx (he x), fun x hx ↦ absurd hx (he x)⟩
  have hew : E e w := by
    obtain ⟨x, hx⟩ := hw.1.2.1
    rcases ord_total h heo hw.1.1 with c | c | c
    · exact c
    · subst c; exact absurd hx (he x)
    · exact absurd c (he w)
  obtain ⟨N, hN⟩ := product_exists h w o
  obtain ⟨Y, hY⟩ := h.powerset N
  -- codes
  have C1 : ∀ a S, E a o → E S Y → ∃ C, E C Y ∧ Code E e a S C := by
    intro a S ha hS
    obtain ⟨C, hC⟩ :=
        sep3 h (P := fun M E e a S q ↦ IsPair E q e a ∨ ∃ n m b, (∀ z, E z m ↔ E z n ∨ z = n) ∧
      Rel E S n b ∧ IsPair E q m b) (by define) e a S N
    refine ⟨C, (hY C).2 fun q hq ↦ ((hC q).1 hq).1, fun q ↦
        (hC q).trans ⟨fun x ↦ x.2, fun x ↦ ⟨?_, x⟩⟩⟩
    rcases x with x | ⟨n, m, b, hm, ⟨q', hq', hqS⟩, hq⟩
    · exact (hN q).2 ⟨e, a, hew, ha, x⟩
    · obtain ⟨n', b', hn', hb', hq''⟩ := (hN q').1 ((hY S).1 hS q' hqS)
      obtain ⟨rfl, rfl⟩ := pair_inj h hq' hq''
      exact (hN q).2 ⟨m, b, limit_succ h hw.1 hn' hm, hb', hq⟩
  have C2 : ∀ a S C C', Code E e a S C → Code E e a S C' → C = C' :=
    fun a S C C' h1 h2 ↦ h.extensionality _ _ fun q ↦ (h1 q).trans (h2 q).symm
  have succ_inj : ∀ n n' m, (∀ z, E z m ↔ E z n ∨ z = n) → (∀ z, E z m ↔ E z n' ∨ z = n') →
      n = n' := by
    intro n n' m h1 h2
    rcases (h2 n).1 ((h1 n).2 (Or.inr rfl)) with c | c
    · rcases (h1 n').1 ((h2 n').2 (Or.inr rfl)) with c' | c'
      · exact (no_two_cycle h c c').elim
      · exact c'.symm
    · exact c
  have C3 : ∀ a S a' S' C, E S Y → E S' Y → Code E e a S C → Code E e a' S' C → a = a' ∧
      ∀ q, E q S → E q S' := by
    intro a S a' S' C hS hS' h1 h2
    constructor
    · obtain ⟨q, hq⟩ := pair_exists h e a
      rcases (h2 q).1 ((h1 q).2 (Or.inl hq)) with hq' | ⟨n, m, b, hm, _, hq'⟩
      · exact (pair_inj h hq hq').2
      · obtain ⟨c, _⟩ := pair_inj h hq hq'
        exact absurd ((hm n).2 (Or.inr rfl)) (c ▸ he n)
    · intro q hq
      obtain ⟨n, b, hn, hb, hqp⟩ := (hN q).1 ((hY S).1 hS q hq)
      obtain ⟨m, hm⟩ := succ_exists h n
      obtain ⟨q', hq'⟩ := pair_exists h m b
      rcases (h2 q').1 ((h1 q').2 (Or.inr ⟨n, m, b, hm, ⟨q, hqp, hq⟩, hq'⟩)) with hc
          | ⟨n', m', b', hm', ⟨q2, hq2, hq2S⟩, hc⟩
      · obtain ⟨c, _⟩ := pair_inj h hq' hc
        exact absurd ((hm n).2 (Or.inr rfl)) (c ▸ he n)
      · obtain ⟨rfl, rfl⟩ := pair_inj h hq' hc
        obtain rfl := succ_inj n n' m hm hm'
        rw [pair_unique h hqp hq2]; exact hq2S
  have C3' : ∀ a S a' S' C, E S Y → E S' Y → Code E e a S C → Code E e a' S' C → a = a' ∧ S = S' :=
    fun a S a' S' C hS hS' h1 h2 ↦ ⟨(C3 a S a' S' C hS hS' h1 h2).1, h.extensionality _ _ fun q ↦
      ⟨(C3 a S a' S' C hS hS' h1 h2).2 q, (C3 a' S' a S C hS' hS h2 h1).2 q⟩⟩
  -- the ordinal `l` of all ordinals that inject into `Y = P(ω × o)`
  obtain ⟨l, hlo, hl⟩ := hartogs h Y
  have heY : E e Y := (hY e).2 fun z hz ↦ absurd hz (he z)
  have hlim : IsLimit E l := by
    refine ⟨hlo, ⟨e, (hl e).2 ⟨heo, ?_⟩⟩, fun x hx ↦ ?_⟩
    · exact injects_of h (G := fun M E _ _ _ x y ↦ x = y) (by define) e e e e Y
        (fun x hx ↦ absurd hx (he x))
        (fun x y y' hx ↦ absurd hx (he x)) (fun x x' y hx ↦ absurd hx (he x))
    · obtain ⟨hxo, i, hi, hinj⟩ := (hl x).1 hx
      obtain ⟨s, hs⟩ := succ_exists h x
      refine ⟨s, (hl s).2 ⟨succ_ord hxo hs, ?_⟩, (hs x).2 (Or.inr rfl)⟩
      -- the code of `(z0, i β)` for `β ∈ x`, and `∅` for `β = x`
      have hcode : ∀ S C, Code E e z0 S C → C ≠ e := by
        rintro S C hC rfl
        obtain ⟨q, hq⟩ := pair_exists h C z0
        exact he q ((hC q).2 (Or.inl hq))
      refine injects_of h (G := fun M E i z0 e β C ↦ (∃ S, Rel E i β S ∧ Code E e z0 S C) ∨
          ((¬ ∃ S, Rel E i β S) ∧ C = e))
        (by define) i z0 e s Y ?_ ?_ ?_
      · intro β hβ
        by_cases hc : ∃ S, Rel E i β S
        · obtain ⟨S, hS⟩ := hc
          obtain ⟨C, hC, hC'⟩ := C1 z0 S hz0 (fun_dom h hi hS).2
          exact ⟨C, hC, Or.inl ⟨S, hS, hC'⟩⟩
        · exact ⟨e, heY, Or.inr ⟨hc, rfl⟩⟩
      · rintro β C C' _ (⟨S, hS, hC⟩ | ⟨hn, rfl⟩) (⟨S', hS', hC'⟩ | ⟨hn', rfl⟩)
        · rw [fun_unique h hi hS hS'] at hC; exact C2 _ _ _ _ hC hC'
        · exact absurd ⟨S, hS⟩ hn'
        · exact absurd ⟨S', hS'⟩ hn
        · rfl
      · rintro β β' C hβ hβ' _ (⟨S, hS, hC⟩ | ⟨hn, rfl⟩) (⟨S', hS', hC'⟩ | ⟨hn', hCe⟩)
        · obtain ⟨_, rfl⟩ := C3' _ _ _ _ _ (fun_dom h hi hS).2 (fun_dom h hi hS').2 hC hC'
          exact hinj _ _ _ hS hS'
        · exact absurd hCe (hcode _ _ hC)
        · exact absurd rfl (hcode _ _ hC')
        · have top : ∀ γ, E γ s → (¬ ∃ S, Rel E i γ S) → γ = x := by
            intro γ hγ hn
            rcases (hs γ).1 hγ with hγ | hγ
            · obtain ⟨S, hS, _⟩ := hi.2 γ hγ; exact absurd ⟨S, hS⟩ hn
            · exact hγ
          rw [top β hβ hn, top β' hβ' hn']
  -- functions from subsets of `o` to `l` are bounded
  have bdd : ∀ a f, IsOrdinal E a → (∀ z, E z a → E z o) → IsFunction E f a l →
      ∃ b, E b l ∧ ∀ x y, Rel E f x y → E y b := by
    intro a f ha hao hf
    obtain ⟨LY, hLY⟩ := product_exists h l Y
    obtain ⟨D, hD⟩ := h.powerset LY
    obtain ⟨g, hg, hgi⟩ :=
        choice_fun h (G := fun M E f Y _ x i ↦ ∃ y, Rel E f x y ∧ IsFunction E i y Y ∧
      ∀ u v t, Rel E i u t → Rel E i v t → u = v) (by define) f Y Y a D (fun x hx ↦ by
        obtain ⟨y, hy, _⟩ := hf.2 x hx
        have hyl := (fun_dom h hf hy).2
        obtain ⟨_, i, hi, hinj⟩ := (hl y).1 hyl
        refine ⟨i, (hD i).2 fun q hq ↦ ?_, y, hy, hi, hinj⟩
        obtain ⟨u, v, hu, hv, hq⟩ := hi.1 q hq
        exact (hLY q).2 ⟨u, v, hlo.1 y hyl u hu, hv, hq⟩)
    obtain ⟨U, hU⟩ := sep3 h (P := fun M E f _ _ β ↦ ∃ x y, Rel E f x y ∧ E β y) (by define) f f f
        l
    have hUo : IsOrdinal E U := by
      refine ⟨fun β hβ γ hγ ↦ ?_, fun β hβ ↦ hlo.2 β ((hU β).1 hβ).1⟩
      obtain ⟨hβl, x, y, hxy, hβy⟩ := (hU β).1 hβ
      have hyl := (fun_dom h hf hxy).2
      exact (hU γ).2 ⟨hlo.1 β hβl γ hγ, x, y, hxy, hlo.2 y hyl β hβy γ hγ⟩
    have hUi : Injects E U Y := by
      refine injects_of h (G := fun M E f g e β C ↦ ∃ x y i S, Rel E f x y ∧ E β y ∧
        (∀ x' y', E x' x → Rel E f x' y' → ¬ E β y') ∧ Rel E g x i ∧ Rel E i β S ∧ Code E e x S C)
        (by define) f g e U Y ?_ ?_ ?_
      · intro β hβ
        obtain ⟨_, x1, y1, hxy1, hβy1⟩ := (hU β).1 hβ
        obtain ⟨x, hx, ⟨y, hxy, hβy⟩, hmin⟩ :=
            exists_min h (P := fun M E f β _ x ↦ ∃ y, Rel E f x y ∧ E β y)
          (by define) f β β a ⟨x1, (fun_dom h hf hxy1).1, y1, hxy1, hβy1⟩
        obtain ⟨i, hi, _⟩ := hg.2 x hx
        obtain ⟨y', hxy', hi', _⟩ := hgi x i hi
        obtain rfl := fun_unique h hf hxy hxy'
        obtain ⟨S, hS, _⟩ := hi'.2 β hβy
        obtain ⟨C, hC, hC'⟩ := C1 x S (hao x hx) (fun_dom h hi' hS).2
        exact ⟨C, hC, x, y, i, S, hxy, hβy, fun x' y' hx' hr hβ' ↦
          hmin x' hx' (fun_dom h hf hr).1 ⟨y', hr, hβ'⟩, hi, hS, hC'⟩
      · rintro β C C' _ ⟨x, y, i, S, hxy, hβy, hm, hi, hS, hC⟩
          ⟨x', y', i', S', hxy', hβy', hm', hi', hS', hC'⟩
        have hxx : x = x' := by
          rcases ord_linear h ha x x' (fun_dom h hf hxy).1 (fun_dom h hf hxy').1 with c | c | c
          · exact absurd hβy (hm' x y c hxy)
          · exact c
          · exact absurd hβy' (hm x' y' c hxy')
        subst hxx
        obtain rfl := fun_unique h hg hi hi'
        obtain ⟨y2, _, hi2, _⟩ := hgi x i hi
        obtain rfl := fun_unique h hi2 hS hS'
        exact C2 _ _ _ _ hC hC'
      · rintro β β' C _ _ _ ⟨x, y, i, S, hxy, hβy, hm, hi, hS, hC⟩
          ⟨x', y', i', S', hxy', hβy', hm', hi', hS', hC'⟩
        obtain ⟨y2, _, hi2, _⟩ := hgi x i hi
        obtain ⟨y3, _, hi3, _⟩ := hgi x' i' hi'
        obtain ⟨rfl, rfl⟩ := C3' _ _ _ _ _ (fun_dom h hi2 hS).2 (fun_dom h hi3 hS').2 hC hC'
        obtain rfl := fun_unique h hg hi hi'
        obtain ⟨y4, _, _, hinj⟩ := hgi x i hi
        exact hinj _ _ _ hS hS'
    have hUl : E U l := (hl U).2 ⟨hUo, hUi⟩
    obtain ⟨b, hb⟩ := succ_exists h U
    refine ⟨b, limit_succ h hlim hUl hb, fun x y hxy ↦ ?_⟩
    have hyl := (fun_dom h hf hxy).2
    rcases ord_subset h (ord_mem hlo hyl) hUo
        (fun z hz ↦ (hU z).2 ⟨hlo.1 y hyl z hz, x, y, hxy, hz⟩) with c | c
    · exact (hb y).2 (Or.inr c)
    · exact (hb y).2 (Or.inl c)
  -- the cofinality `k` of `l`
  obtain ⟨l', hl'⟩ := succ_exists h l
  have hl'o := succ_ord hlo hl'
  obtain ⟨k, hkl, ⟨c0, hc0, hc0u⟩, hkmin⟩ :=
      exists_min h (P := fun M E l _ _ k ↦ ∃ c, IsFunction E c k l ∧
      ¬ ∃ b, E b l ∧ ∀ x y, Rel E c x y → E y b) (by define) l l l l' (by
    obtain ⟨c, hc1, hc2⟩ := exists_graph h (G := fun M E _ _ _ x y ↦ x = y) (by define) l l l l l
    refine ⟨l, (hl' l).2 (Or.inr rfl), c, ⟨hc1, fun x hx ↦ ⟨x, (hc2 _ _).2 ⟨hx, hx, rfl⟩,
      fun y hy ↦ ((hc2 _ _).1 hy).2.2.symm⟩⟩, ?_⟩
    rintro ⟨b, hb, hb'⟩
    exact irrefl h b (hb' b b ((hc2 _ _).2 ⟨hb, hb, rfl⟩)))
  have hko := ord_mem hl'o hkl
  have small : ∀ z, E z k → ∀ c, IsFunction E c z l → ∃ b, E b l ∧ ∀ x y, Rel E c x y → E y b := by
    intro z hz c hc
    by_contra hn
    exact hkmin z hz (hl'o.1 k hkl z hz) ⟨c, hc, hn⟩
  have hok : E o k := by
    rcases ord_total h ho hko with c | c | c
    · exact c
    · subst c; exact absurd (bdd o c0 ho (fun z hz ↦ hz) hc0) hc0u
    · exact absurd (bdd k c0 hko (fun z hz ↦ ho.1 k c z hz) hc0) hc0u
  -- restriction of `c0`
  have restr : ∀ z, E z k → ∃ b, E b l ∧ ∀ x y, E x z → Rel E c0 x y → E y b := by
    intro z hz
    obtain ⟨c, hc1, hc2⟩ := exists_graph h (G := fun M E c0 _ _ x y ↦ Rel E c0 x y) (by define) c0
        c0 c0 z l
    obtain ⟨b, hb, hb'⟩ := small z hz c ⟨hc1, fun x hx ↦ by
      obtain ⟨y, hy, hy'⟩ := hc0.2 x (hko.1 z hz x hx)
      exact ⟨y, (hc2 _ _).2 ⟨hx, (fun_dom h hc0 hy).2, hy⟩, fun y2 h2 ↦
          hy' y2 ((hc2 _ _).1 h2).2.2⟩⟩
    exact ⟨b, hb, fun x y hx hxy ↦ hb' x y ((hc2 _ _).2 ⟨hx, (fun_dom h hc0 hxy).2, hxy⟩)⟩
  have hklim : IsLimit E k := by
    refine ⟨hko, ⟨o, hok⟩, fun x hx ↦ ?_⟩
    obtain ⟨s, hs⟩ := succ_exists h x
    rcases ord_total h (succ_ord (ord_mem hko hx) hs) hko with c | c | c
    · exact ⟨s, c, (hs x).2 (Or.inr rfl)⟩
    · exfalso
      subst c
      obtain ⟨b1, hb1, hb1'⟩ := restr x hx
      obtain ⟨v, hv, hv'⟩ := hc0.2 x hx
      obtain ⟨t, ht⟩ := succ_exists h v
      have htl := limit_succ h hlim (fun_dom h hc0 hv).2 ht
      -- the larger one of `b1` and `v + 1` is a bound
      have fin : ∀ b, E b l → (∀ z, E z b1 → E z b) → E v b → False := by
        intro b hb h1 h2
        refine hc0u ⟨b, hb, fun y z hyz ↦ ?_⟩
        rcases (hs y).1 (fun_dom h hc0 hyz).1 with c | rfl
        · exact h1 z (hb1' y z c hyz)
        · rw [fun_unique h hc0 hyz hv]; exact h2
      rcases ord_total h (ord_mem hlo hb1) (ord_mem hlo htl) with c | c | c
      · exact fin t htl (fun z hz ↦ (ord_mem hlo htl).1 b1 c z hz) ((ht v).2 (Or.inr rfl))
      · subst c; exact fin b1 hb1 (fun z hz ↦ hz) ((ht v).2 (Or.inr rfl))
      · exact fin b1 hb1 (fun z hz ↦ hz) ((ord_mem hlo hb1).1 t c v ((ht v).2 (Or.inr rfl)))
    · rcases (hs k).1 c with c | rfl
      · exact (no_two_cycle h c hx).elim
      · exact absurd hx (irrefl h _)
  have hel : E e l := by
    obtain ⟨x, hx⟩ := hlim.2.1
    rcases ord_total h heo hlo with c | c | c
    · exact c
    · subst c; exact absurd hx (he x)
    · exact absurd c (he l)
  refine ⟨k, hok, ⟨hko, ?_⟩, hklim, ?_⟩
  · -- `k` is a cardinal
    rintro a ha ⟨i, hi, hinj⟩
    obtain ⟨c, hc1, hc2⟩ :=
        exists_graph h (G := fun M E i c0 e y v ↦ (∃ x, Rel E i x y ∧ Rel E c0 x v) ∨
      ((¬ ∃ x, Rel E i x y) ∧ v = e)) (by define) i c0 e a l
    obtain ⟨b, hb, hb'⟩ := small a ha c ⟨hc1, fun y hy ↦ by
      by_cases hc : ∃ x, Rel E i x y
      · obtain ⟨x, hx⟩ := hc
        obtain ⟨v, hv, _⟩ := hc0.2 x (fun_dom h hi hx).1
        refine ⟨v, (hc2 _ _).2 ⟨hy, (fun_dom h hc0 hv).2, Or.inl ⟨x, hx, hv⟩⟩, fun v' hv' ↦ ?_⟩
        rcases ((hc2 _ _).1 hv').2.2 with ⟨x', hx', hv'⟩ | ⟨hn, _⟩
        · obtain rfl := hinj _ _ _ hx hx'
          exact fun_unique h hc0 hv' hv
        · exact absurd ⟨x, hx⟩ hn
      · refine ⟨e, (hc2 _ _).2 ⟨hy, hel, Or.inr ⟨hc, rfl⟩⟩, fun v' hv' ↦ ?_⟩
        rcases ((hc2 _ _).1 hv').2.2 with ⟨x', hx', _⟩ | ⟨_, hv'⟩
        · exact absurd ⟨x', hx'⟩ hc
        · exact hv'⟩
    refine hc0u ⟨b, hb, fun x v hv ↦ ?_⟩
    obtain ⟨y, hy, _⟩ := hi.2 x (fun_dom h hc0 hv).1
    exact hb' y v ((hc2 _ _).2 ⟨(fun_dom h hi hy).2, (fun_dom h hc0 hv).2, Or.inl ⟨x, hy, hv⟩⟩)
  · -- functions from smaller ordinals are bounded
    intro a f ha hf
    by_contra hub
    push Not at hub
    obtain ⟨d, hd1, hd2⟩ := exists_graph h (G := fun M E f c0 _ y b ↦ ∃ z, Rel E f y z ∧
      (∀ x v, E x z → Rel E c0 x v → E v b) ∧ ∀ b', E b' b → ¬ ∀ x v, E x z → Rel E c0 x v → E v b')
      (by define) f c0 c0 a l
    obtain ⟨b, hb, hb'⟩ := small a ha d ⟨hd1, fun y hy ↦ by
      obtain ⟨z, hz, _⟩ := hf.2 y hy
      obtain ⟨b0, hb0, hb0'⟩ := restr z (fun_dom h hf hz).2
      obtain ⟨b, hb, hbz, hbmin⟩ :=
          exists_min h (P := fun M E c0 z _ b ↦ ∀ x v, E x z → Rel E c0 x v → E v b)
        (by define) c0 z z l ⟨b0, hb0, hb0'⟩
      refine ⟨b, (hd2 _ _).2 ⟨hy, hb, z, hz, hbz, fun b' h1 ↦ hbmin b' h1 (hlo.1 b hb b' h1)⟩,
          fun b2 h2 ↦ ?_⟩
      obtain ⟨_, hb2, z2, hz2, h3, h4⟩ := (hd2 _ _).1 h2
      obtain rfl := fun_unique h hf hz hz2
      rcases ord_linear h hlo b2 b hb2 hb with c | c | c
      · exact absurd h3 (hbmin b2 c hb2)
      · exact c
      · exact absurd hbz (h4 b c)⟩
    refine hc0u ⟨b, hb, fun x v hv ↦ ?_⟩
    have hxk := (fun_dom h hc0 hv).1
    obtain ⟨s, hs⟩ := succ_exists h x
    obtain ⟨y, z, hyz, hzs⟩ := hub s (limit_succ h hklim hxk hs)
    have hzk := (fun_dom h hf hyz).2
    have hxz : E x z := by
      rcases ord_linear h hko x z hxk hzk with c | c | c
      · exact c
      · exact absurd ((hs z).2 (Or.inr c.symm)) hzs
      · exact absurd ((hs z).2 (Or.inl c)) hzs
    obtain ⟨by', hby, _⟩ : ∃ b', Rel E d y b' ∧ True := by
      have hya := (fun_dom h hf hyz).1
      obtain ⟨b0, hb0, hb0'⟩ := restr z hzk
      obtain ⟨b1, hb1, hbz, hbmin⟩ :=
          exists_min h (P := fun M E c0 z _ b ↦ ∀ x v, E x z → Rel E c0 x v → E v b)
        (by define) c0 z z l ⟨b0, hb0, hb0'⟩
      exact ⟨b1, (hd2 _ _).2 ⟨hya, hb1, z, hyz, hbz, fun b' h1 ↦ hbmin b' h1 (hlo.1 b1 hb1 b' h1)⟩,
          trivial⟩
    obtain ⟨_, _, z2, hz2, h3, _⟩ := (hd2 _ _).1 hby
    obtain rfl := fun_unique h hf hyz hz2
    exact (ord_mem hlo hb).1 by' (hb' y by' hby) v (h3 x v hxz hv)

/-- The conclusion is never vacuous: in every model there is an `ω₁` and a regular cardinal above
it. -/
theorem never_vacuous : ∃ a k, IsOmega1 E a ∧ E a k ∧ NoAronszajn.IsRegular E k := by
  obtain ⟨a, ha⟩ := omega1_exists h
  obtain ⟨w, hw, h1, _⟩ := ha.2
  have : ∃ z, E z a := by
    by_contra hn
    push Not at hn
    exact h1 (injects_of h (G := fun M E _ _ _ x y ↦ x = y) (by define) a a a a w
        (fun x hx ↦ absurd hx (hn x))
      (fun x y y' hx ↦ absurd hx (hn x)) (fun x x' y hx ↦ absurd hx (hn x)))
  obtain ⟨z, hz⟩ := this
  obtain ⟨k, hk, hk'⟩ := regular_exists h ha.1 hz
  exact ⟨a, k, ha, hk, hk'⟩

end

end NoAronszajnTests
