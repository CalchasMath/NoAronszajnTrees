module

public import NoAronszajnTests.FirstOrder

/-!
# Elementary set theory in an arbitrary model

Standard facts in an arbitrary model of `NoAronszajn.ZFC`, which need not be well-founded from
outside: ordered pairs and products exist, the theorem of Cantor holds, ordinals are comparable, ω
exists and is unique, ω₁ is unique, and the height of a node of a tree is unique.
-/

@[expose] public section

set_option linter.unusedVariables false
universe u

namespace NoAronszajnTests

open NoAronszajn
section
variable {M : Type u} {E : M → M → Prop} (h : ZFC E)
include h

/-- Separation with three parameters, for any first-order property -/
theorem sep3 {P : ∀ M : Type u, (M → M → Prop) → M → M → M → M → Prop}
    (hP : IsFirstOrder (n := 4) (fun M E v ↦ P M E (v 0) (v 1) (v 2) (v 3))) (a b c x : M) :
    ∃ z, ∀ u, E u z ↔ E u x ∧ P M E a b c u := by
  obtain ⟨φ, hφ⟩ := hP
  obtain ⟨z, hz⟩ := h.separation 3 φ ![a, b, c] x
  exact ⟨z, fun u ↦ (hz u).trans (and_congr_right fun _ ↦ hφ M E _)⟩

/-- Replacement with two parameters, for any first-order property -/
theorem rep2 {P : ∀ M : Type u, (M → M → Prop) → M → M → M → M → Prop}
    (hP : IsFirstOrder (n := 4) (fun M E v ↦ P M E (v 0) (v 1) (v 2) (v 3))) (a b x : M)
    (hf : ∀ u, E u x → ∃! v, P M E a b u v) :
    ∃ z, ∀ v, E v z ↔ ∃ u, E u x ∧ P M E a b u v := by
  obtain ⟨φ, hφ⟩ := hP
  have key : ∀ u v, φ.Holds E (Fin.snoc (α := fun _ ↦ M) (Fin.snoc (α := fun _ ↦ M) ![a, b] u) v) ↔
      P M E a b u v :=
    fun u v ↦ hφ M E _
  obtain ⟨z, hz⟩ := h.replacement 2 φ ![a, b] x (by simpa only [key] using hf)
  exact ⟨z, by simpa only [key] using hz⟩

/-- There is no set of all sets (Russell). -/
theorem no_universal_set : ¬ ∃ V, ∀ x, E x V := by
  rintro ⟨V, hV⟩
  obtain ⟨z, hz⟩ := sep3 h (P := fun M E _ _ _ u ↦ ¬ E u u) (by define) V V V V
  have := hz z; have := hV z; tauto

/-- Singletons exist. -/
theorem singleton (a : M) : ∃ s, ∀ z, E z s ↔ z = a := by
  obtain ⟨s, hs⟩ := h.pairing a a
  exact ⟨s, fun z ↦ (hs z).trans (or_self_iff)⟩

theorem irrefl (x : M) : ¬ E x x := by
  intro hx
  obtain ⟨s, hs⟩ := singleton h x
  obtain ⟨y, hy, hmin⟩ := h.foundation s ⟨x, (hs x).2 rfl⟩
  rw [hs] at hy; subst hy
  exact hmin y hx ((hs y).2 rfl)

/-- `y ∪ {y}` exists. -/
theorem succ_exists (y : M) : ∃ s, ∀ z, E z s ↔ E z y ∨ z = y := by
  obtain ⟨t, ht⟩ := singleton h y
  obtain ⟨p, hp⟩ := h.pairing y t
  obtain ⟨s, hs⟩ := h.union p
  refine ⟨s, fun z ↦ (hs z).trans ?_⟩
  constructor
  · rintro ⟨w, hw, hz⟩
    rcases (hp w).1 hw with rfl | rfl
    · exact Or.inl hz
    · exact Or.inr ((ht z).1 hz)
  · rintro (hz | hz)
    · exact ⟨y, (hp y).2 (Or.inl rfl), hz⟩
    · exact ⟨t, (hp t).2 (Or.inr rfl), (ht z).2 hz⟩

/-- Ordered pairs exist and determine their components. -/
theorem pair_exists (a b : M) : ∃ p, IsPair E p a b := by
  obtain ⟨s, hs⟩ := singleton h a
  obtain ⟨t, ht⟩ := h.pairing a b
  obtain ⟨p, hp⟩ := h.pairing s t
  refine ⟨p, fun u ↦ (hp u).trans (or_congr ⟨?_, ?_⟩ ⟨?_, ?_⟩)⟩
  · rintro rfl; exact hs
  · intro hu; exact h.extensionality _ _ fun z ↦ (hu z).trans (hs z).symm
  · rintro rfl; exact ht
  · intro hu; exact h.extensionality _ _ fun z ↦ (hu z).trans (ht z).symm

theorem pair_unique {p q a b : M} (hp : IsPair E p a b) (hq : IsPair E q a b) : p = q :=
  h.extensionality _ _ fun z ↦ (hp z).trans (hq z).symm

theorem pair_inj {p a b c d : M} (h1 : IsPair E p a b) (h2 : IsPair E p c d) : a = c ∧ b = d := by
  obtain ⟨s, hs⟩ := singleton h a
  obtain ⟨t, ht⟩ := h.pairing a b
  obtain ⟨s', hs'⟩ := singleton h c
  obtain ⟨t', ht'⟩ := h.pairing c d
  have hac : a = c := by
    rcases (h2 s).1 ((h1 s).2 (Or.inl hs)) with e | e
    · exact (e a).1 ((hs a).2 rfl)
    · exact ((hs c).1 ((e c).2 (Or.inl rfl))).symm
  subst hac
  refine ⟨rfl, ?_⟩
  have hb : b = a ∨ b = d := by
    rcases (h2 t).1 ((h1 t).2 (Or.inr ht)) with e | e
    · exact Or.inl ((e b).1 ((ht b).2 (Or.inr rfl)))
    · exact (e b).1 ((ht b).2 (Or.inr rfl))
  have hd : d = a ∨ d = b := by
    rcases (h1 t').1 ((h2 t').2 (Or.inr ht')) with e | e
    · exact Or.inl ((e d).1 ((ht' d).2 (Or.inr rfl)))
    · exact (e d).1 ((ht' d).2 (Or.inr rfl))
  rcases hb with rfl | hb
  · rcases hd with hd | hd <;> exact hd.symm
  · exact hb

/-- The product of two sets exists (Replacement twice, then Union). -/
theorem product_exists (a b : M) : ∃ c, ∀ p, E p c ↔ ∃ x y, E x a ∧ E y b ∧ IsPair E p x y := by
  have h1 : ∀ x, ∃ w, ∀ p, E p w ↔ ∃ y, E y b ∧ IsPair E p x y := fun x ↦
    rep2 h (P := fun M E x _ y p ↦ IsPair E p x y) (by define) x x b
      (fun y _ ↦ by
        obtain ⟨p, hp⟩ := pair_exists h x y; exact ⟨p, hp, fun q hq ↦ pair_unique h hq hp⟩)
  obtain ⟨S, hS⟩ := rep2 h (P := fun M E b _ x w ↦ ∀ p, E p w ↔ ∃ y, E y b ∧ IsPair E p x y)
      (by define) b b a
    (fun x _ ↦ by
      obtain ⟨w, hw⟩ := h1 x
      exact ⟨w, hw, fun w' hw' ↦ h.extensionality _ _ fun z ↦ (hw' z).trans (hw z).symm⟩)
  obtain ⟨c, hc⟩ := h.union S
  refine ⟨c, fun p ↦ (hc p).trans ⟨?_, ?_⟩⟩
  · rintro ⟨w, hw, hp⟩
    obtain ⟨x, hx, hxw⟩ := (hS w).1 hw
    obtain ⟨y, hy, hp⟩ := (hxw p).1 hp
    exact ⟨x, y, hx, hy, hp⟩
  · rintro ⟨x, y, hx, hy, hp⟩
    obtain ⟨w, hw⟩ := h1 x
    exact ⟨w, (hS w).2 ⟨x, hx, hw⟩, (hw p).2 ⟨y, hy, hp⟩⟩

/-- Cantor: the power set does not inject. -/
theorem cantor {x y : M} (hy : ∀ u, E u y ↔ ∀ w, E w u → E w x) : ¬ Injects E y x := by
  rintro ⟨f, hf, hinj⟩
  obtain ⟨d, hd⟩ := sep3 h (P := fun M E f y _ n ↦ ∃ u, E u y ∧ Rel E f u n ∧ ¬ E n u) (by define)
      f y x x
  have hdy : E d y := (hy d).2 fun w hw ↦ ((hd w).1 hw).1
  obtain ⟨n, hn, _⟩ := hf.2 d hdy
  have hnx : E n x := by
    obtain ⟨p, hp, hpf⟩ := hn
    obtain ⟨a, b, ha, hb, hab⟩ := hf.1 p hpf
    rw [(pair_inj h hp hab).2]; exact hb
  by_cases hnd : E n d
  · obtain ⟨_, u, hu, hun, hnu⟩ := (hd n).1 hnd
    rw [hinj _ _ _ hun hn] at hnu; exact hnu hnd
  · exact hnd ((hd n).2 ⟨hnx, d, hdy, hn, hnd⟩)

/-- Every non-empty first-order part of a set has an `E`-minimal element. -/
theorem exists_min {P : ∀ M : Type u, (M → M → Prop) → M → M → M → M → Prop}
    (hP : IsFirstOrder (n := 4) (fun M E v ↦ P M E (v 0) (v 1) (v 2) (v 3))) (a b c x : M)
    (hx : ∃ u, E u x ∧ P M E a b c u) :
    ∃ m, E m x ∧ P M E a b c m ∧ ∀ z, E z m → E z x → ¬ P M E a b c z := by
  obtain ⟨s, hs⟩ := sep3 h hP a b c x
  obtain ⟨u, hu⟩ := hx
  obtain ⟨m, hm, hmin⟩ := h.foundation s ⟨u, (hs u).2 hu⟩
  exact ⟨m, ((hs m).1 hm).1, ((hs m).1 hm).2, fun z hz hzx hP ↦ hmin z hz ((hs z).2 ⟨hzx, hP⟩)⟩

omit h in
theorem ord_mem {a x : M} (ha : IsOrdinal E a) (hx : E x a) : IsOrdinal E x :=
  ⟨ha.2 x hx, fun z hz ↦ ha.2 z (ha.1 x hx z hz)⟩

/-- The elements of an ordinal are linearly ordered by `E` (so, with Foundation, well-ordered inside
the model). -/
theorem ord_linear {a : M} (ha : IsOrdinal E a) : ∀ x y, E x a → E y a → E x y ∨ x = y ∨ E y x := by
  by_contra hcon
  push Not at hcon
  obtain ⟨x1, y1, hx1, hy1, hxy1⟩ := hcon
  obtain ⟨x, hx, ⟨y0, hy0, hy0'⟩, hxmin⟩ := exists_min h
    (P := fun M E a _ _ u ↦ ∃ y, E y a ∧ ¬ (E u y ∨ u = y ∨ E y u)) (by define) a a a a
    ⟨x1, hx1, y1, hy1, by tauto⟩
  obtain ⟨y, hy, hxy, hymin⟩ := exists_min h
    (P := fun M E x _ _ u ↦ ¬ (E x u ∨ x = u ∨ E u x)) (by define) x x x a ⟨y0, hy0, hy0'⟩
  refine hxy (Or.inr (Or.inl (h.extensionality _ _ fun z ↦ ⟨fun hz ↦ ?_, fun hz ↦ ?_⟩)))
  · have h1 : E z y ∨ z = y ∨ E y z := by
      by_contra hc; exact hxmin z hz (ha.1 x hx z hz) ⟨y, hy, hc⟩
    rcases h1 with e | e | e
    · exact e
    · subst e; exact absurd (Or.inr (Or.inr hz)) hxy
    · exact absurd (Or.inr (Or.inr (ha.2 x hx z hz y e))) hxy
  · have h1 := not_not.1 (hymin z hz (ha.1 y hy z hz))
    rcases h1 with e | e | e
    · exact absurd (Or.inl (ha.2 y hy z hz x e)) hxy
    · subst e; exact absurd (Or.inl hz) hxy
    · exact e

theorem ord_subset {a b : M} (ha : IsOrdinal E a) (hb : IsOrdinal E b) (hab : ∀ z, E z a → E z b) :
    a = b ∨ E a b := by
  by_cases hc : ∃ u, E u b ∧ ¬ E u a
  · obtain ⟨m, hm, hma, hmin⟩ := exists_min h (P := fun M E a _ _ u ↦ ¬ E u a) (by define) a a a b
      hc
    refine Or.inr ?_
    have : a = m := h.extensionality _ _ fun z ↦ ⟨fun hz ↦ ?_, fun hz ↦ ?_⟩
    · rw [this]; exact hm
    · rcases ord_linear h hb z m (hab z hz) hm with e | e | e
      · exact e
      · subst e; exact absurd hz hma
      · exact absurd (ha.1 z hz m e) hma
    · exact not_not.1 (hmin z hz (hb.1 m hm z hz))
  · push Not at hc
    exact Or.inl (h.extensionality _ _ fun z ↦ ⟨hab z, hc z⟩)

/-- Any two ordinals are comparable. -/
theorem ord_total {a b : M} (ha : IsOrdinal E a) (hb : IsOrdinal E b) : E a b ∨ a = b ∨ E b a := by
  obtain ⟨c, hc⟩ := sep3 h (P := fun M E b _ _ u ↦ E u b) (by define) b b b a
  have hco : IsOrdinal E c :=
    ⟨fun x hx y hy ↦ (hc y).2 ⟨ha.1 x ((hc x).1 hx).1 y hy, hb.1 x ((hc x).1 hx).2 y hy⟩,
      fun x hx ↦ ha.2 x ((hc x).1 hx).1⟩
  rcases ord_subset h hco ha (fun z hz ↦ ((hc z).1 hz).1) with e | e
  · subst e
    rcases ord_subset h ha hb (fun z hz ↦ ((hc z).1 hz).2) with e | e
    · exact Or.inr (Or.inl e)
    · exact Or.inl e
  · rcases ord_subset h hco hb (fun z hz ↦ ((hc z).1 hz).2) with e' | e'
    · subst e'; exact Or.inr (Or.inr e)
    · exact absurd ((hc c).2 ⟨e, e'⟩) (irrefl h c)

/-- `ω` exists in every model, and it is unique. -/
theorem omega_exists : ∃ w, IsOmega E w := by
  obtain ⟨I, ⟨e, heI, he⟩, hI⟩ := h.infinity
  obtain ⟨W, hW⟩ := sep3 h (P := fun M E _ _ _ n ↦ IsOrdinal E n ∧ ¬ IsLimit E n ∧ ∀ m, E m n →
      ¬ IsLimit E m)
    (by define) I I I I
  have fin_mem : ∀ n, (IsOrdinal E n ∧ ¬ IsLimit E n ∧ ∀ m, E m n → ¬ IsLimit E m) → E n I := by
    intro n hn
    by_contra hnI
    obtain ⟨n', hn'⟩ := succ_exists h n
    obtain ⟨m, hm, hmI, hmin⟩ := exists_min h (P := fun M E I _ _ u ↦ ¬ E u I) (by define) I I I n'
      ⟨n, (hn' n).2 (Or.inr rfl), hnI⟩
    have hmF : IsOrdinal E m ∧ ¬ IsLimit E m ∧ ∀ z, E z m → ¬ IsLimit E z := by
      rcases (hn' m).1 hm with hmn | rfl
      · exact ⟨ord_mem hn.1 hmn, hn.2.2 m hmn, fun z hz ↦ hn.2.2 z (hn.1.1 m hmn z hz)⟩
      · exact hn
    by_cases hme : ∃ x, E x m
    · have hl : ¬ ∀ x, E x m → ∃ y, E y m ∧ E x y := fun hl ↦ hmF.2.1 ⟨hmF.1, hme, hl⟩
      push Not at hl
      obtain ⟨x, hxm, hx⟩ := hl
      have hxI : E x I := by
        by_contra hxI
        refine hmin x hxm ?_ hxI
        rcases (hn' m).1 hm with hmn | rfl
        · exact (hn' x).2 (Or.inl (hn.1.1 m hmn x hxm))
        · exact (hn' x).2 (Or.inl hxm)
      obtain ⟨s, hsI, hs⟩ := hI x hxI
      have : s = m := h.extensionality _ _ fun z ↦ (hs z).trans ⟨?_, fun hz ↦ ?_⟩
      · exact hmI (this ▸ hsI)
      · rintro (hz | rfl)
        · exact hmF.1.1 x hxm z hz
        · exact hxm
      · rcases ord_linear h hmF.1 z x hz hxm with e | e | e
        · exact Or.inl e
        · exact Or.inr e
        · exact absurd e (hx z hz)
    · have : e = m := h.extensionality _ _ fun z ↦
        ⟨fun hz ↦ absurd hz (he z), fun hz ↦ absurd ⟨z, hz⟩ hme⟩
      exact hmI (this ▸ heI)
  have hW' : ∀ n, E n W ↔ (IsOrdinal E n ∧ ¬ IsLimit E n ∧ ∀ m, E m n → ¬ IsLimit E m) :=
    fun n ↦ (hW n).trans ⟨fun x ↦ x.2, fun x ↦ ⟨fin_mem n x, x⟩⟩
  refine ⟨W, ⟨⟨fun x hx y hy ↦ ?_, fun x hx ↦ ((hW' x).1 hx).1.1⟩, ⟨e, ?_⟩, fun x hx ↦ ?_⟩,
    fun x hx ↦ ((hW' x).1 hx).2.1⟩
  · obtain ⟨h1, h2, h3⟩ := (hW' x).1 hx
    exact (hW' y).2 ⟨ord_mem h1 hy, h3 y hy, fun z hz ↦ h3 z (h1.1 y hy z hz)⟩
  · exact (hW' e).2 ⟨⟨fun x hx ↦ absurd hx (he x), fun x hx ↦ absurd hx (he x)⟩,
      fun hl ↦ by obtain ⟨x, hx⟩ := hl.2.1; exact he x hx, fun x hx ↦ absurd hx (he x)⟩
  · obtain ⟨h1, h2, h3⟩ := (hW' x).1 hx
    obtain ⟨s, hs⟩ := succ_exists h x
    refine ⟨s, (hW' s).2 ⟨⟨?_, ?_⟩, ?_, ?_⟩, (hs x).2 (Or.inr rfl)⟩
    · intro y hy z hz
      rcases (hs y).1 hy with hy | rfl
      · exact (hs z).2 (Or.inl (h1.1 y hy z hz))
      · exact (hs z).2 (Or.inl hz)
    · intro y hy
      rcases (hs y).1 hy with hy | rfl
      · exact h1.2 y hy
      · exact h1.1
    · intro hl
      obtain ⟨y, hy, hxy⟩ := hl.2.2 x ((hs x).2 (Or.inr rfl))
      rcases (hs y).1 hy with hy | rfl
      · exact irrefl h x (h1.1 y hy x hxy)
      · exact irrefl h _ hxy
    · intro y hy
      rcases (hs y).1 hy with hy | rfl
      · exact h3 y hy
      · exact h2

theorem omega_unique {v w : M} (hv : IsOmega E v) (hw : IsOmega E w) : v = w := by
  rcases ord_total h hv.1.1 hw.1.1 with e | e | e
  · exact absurd hv.1 (hw.2 v e)
  · exact e
  · exact absurd hw.1 (hv.2 w e)

/-- `ω₁` is unique. (That it exists is part of the claim of the main theorem; see also
`NoAronszajnTests.NotVacuous`.) -/
theorem omega1_unique {a b : M} (ha : IsOmega1 E a) (hb : IsOmega1 E b) : a = b := by
  obtain ⟨ha1, v, hv, ha2, ha3⟩ := ha
  obtain ⟨hb1, w, hw, hb2, hb3⟩ := hb
  obtain rfl := omega_unique h hv hw
  rcases ord_total h ha1 hb1 with e | e | e
  · exact absurd (hb3 a e) ha2
  · exact e
  · exact absurd (ha3 b e) hb2

/-- The value of an internal function is unique, also outside its domain. -/
theorem fun_unique {f a b x y z : M} (hf : IsFunction E f a b) (h1 : Rel E f x y)
    (h2 : Rel E f x z) : y = z := by
  have hx : E x a := by
    obtain ⟨p, hp, hpf⟩ := h1
    obtain ⟨c, d, hc, _, hcd⟩ := hf.1 p hpf
    rw [(pair_inj h hp hcd).1]; exact hc
  exact (hf.2 x hx).unique h1 h2

theorem fun_dom {f a b x y : M} (hf : IsFunction E f a b) (h1 : Rel E f x y) : E x a ∧ E y b := by
  obtain ⟨p, hp, hpf⟩ := h1
  obtain ⟨c, d, hc, hd, hcd⟩ := hf.1 p hpf
  obtain ⟨rfl, rfl⟩ := pair_inj h hp hcd
  exact ⟨hc, hd⟩

/-- The height of a node is unique, in every model (rigidity of ordinals inside the model). -/
theorem height_unique {T R t a b : M} (ha : HasHeight E T R t a) (hb : HasHeight E T R t b) :
    a = b := by
  obtain ⟨hao, p, f, hp, hf, hfi⟩ := ha
  obtain ⟨hbo, q, g, hq, hg, hgi⟩ := hb
  obtain rfl : p = q := h.extensionality _ _ fun z ↦ (hp z).trans (hq z).symm
  -- `f` and `g` agree
  have key : ∀ y c, Rel E g y c → Rel E f y c := by
    by_contra hcon
    push Not at hcon
    obtain ⟨y0, c0, h1, h2⟩ := hcon
    obtain ⟨c, hc, ⟨y, hyc, hyf⟩, hmin⟩ := exists_min h
      (P := fun M E f g _ c ↦ ∃ y, Rel E g y c ∧ ¬ Rel E f y c) (by define) f g g b
      ⟨c0, (fun_dom h hg.1 h1).2, y0, h1, h2⟩
    have hyp := (fun_dom h hg.1 hyc).1
    obtain ⟨d, hyd, _⟩ := hf.1.2 y hyp
    have hda := (fun_dom h hf.1 hyd).2
    -- below `c` the two functions agree
    have hlow : ∀ z x, E z c → Rel E g x z → Rel E f x z := by
      intro z x hz hx
      by_contra hc'
      exact hmin z hz (hbo.1 c hc z hz) ⟨x, hx, hc'⟩
    have hcd : ∀ z, E z c → E z d := by
      intro z hz
      obtain ⟨x, hx, _⟩ := hg.2 z (hbo.1 c hc z hz)
      exact (hfi _ _ _ _ (hlow z x hz hx) hyd).1 ((hgi _ _ _ _ hx hyc).2 hz)
    rcases ord_subset h (ord_mem hbo hc) (ord_mem hao hda) hcd with e | e
    · subst e; exact hyf hyd
    · obtain ⟨x, hx, _⟩ := hf.2 c (hao.1 d hda c e)
      have hxy := (hfi _ _ _ _ hx hyd).2 e
      obtain ⟨c', hc', _⟩ := hg.1.2 x (fun_dom h hf.1 hx).1
      have h3 := (hgi _ _ _ _ hc' hyc).1 hxy
      have := fun_unique h hf.1 hx (hlow c' x h3 hc')
      subst this; exact irrefl h c h3
  have hba : ∀ z, E z b → E z a := by
    intro z hz
    obtain ⟨x, hx, _⟩ := hg.2 z hz
    exact (fun_dom h hf.1 (key x z hx)).2
  refine h.extensionality _ _ fun z ↦ ⟨fun hz ↦ ?_, hba z⟩
  obtain ⟨x, hx, _⟩ := hf.2 z hz
  obtain ⟨c, hc, _⟩ := hg.1.2 x (fun_dom h hf.1 hx).1
  have := fun_unique h hf.1 hx (key x c hc)
  subst this; exact (fun_dom h hg.1 hc).2

end

end NoAronszajnTests
