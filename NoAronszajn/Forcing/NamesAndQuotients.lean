module

public import Mathlib.Order.Heyting.Hom
public import TauCeti.SetTheory.Forcing.Antichain
public import TauCeti.SetTheory.Forcing.RegularCompletion.Equivalence
public import NoAronszajn.Forcing.SystemsAndTrees

/-!
# Names for elements, and quotients

Most names in this proof are names for elements of the ground model: for ordinals, for nodes of a
tree, or for conditions of another partial ordering. It would be awkward to work with arbitrary
P-names here. What do we really need to know about a name for an element of a ground model set X?
Only which conditions decide its value, and which value they give. So we define a name to be a
relation "c decides that the value is x". It is kept by extensions, it gives at most one value at
each condition, and it gives a value below every condition. This is `ElementName C X`. We do not
need that the partial ordering is separative, and we do not have to choose maximal antichains each
time. The mixing lemma takes a simple form (`ElementName.choose`): if below every condition we find
a value with a certain property, then there is a name all of whose values have this property.

**The idea.** The second half of the chapter is about projections π : F → P. The question behind it
is always the same: how much larger than V^P can V^F be? We isolate three statements. First, what is
regular in V^F is regular in V^P, and the d-c.c. passes from F to P as well. Secondly, the quotient
F/P may add no new sequences of length less than d. We express this by names: every family of fewer
than d names over F agrees, below some condition, with a family of names over P
(`Posets.AddsNoSequences`). Thirdly, F may be the image of a product Q × P under a projection which
keeps the coordinate in P (`Posets.CoveredIteration`). The typical example is a two-step iteration P
∗ Q̇, which is a projection of the product of P and the term forcing for Q̇. This situation occurs
over and over again, because products are much easier to handle than iterations.

Easton's lemma is a theorem about products, and most of our partial orderings are only projections
of products. Fortunately this is enough. We say that C *factors at a* if below every condition it is
a projection of the product of a <a-closed partial ordering and one with the a-c.c.
(`Posets.FactorsUpToProjection`). Then C preserves the regularity of a. Moreover, let F be a
projection of Q × P as above. If Q is <d-closed and P factors at d, then F/P adds no new sequences
of length less than d. The reason is this. By Easton's lemma one condition of the closed factors
reduces the given names in such a way that the remaining decisions are made by the factor with the
d-c.c., and these decisions can be seen in V^P. All statements of this kind follow from one theorem,
`Posets.addsNoSequences_of_cover`.

In this way we obtain a small language in which later chapters speak about extensions of extensions.
The reader may skim the chapter and come back to it when one of the notions is used.

## Main definitions

* `ElementName`: a name for an element of a ground model set.
* `Posets.PosetPreservesRegular`: a partial ordering preserves the regularity of d.
* `Posets.Projection.HasDenseImage`: the image of a projection is dense.
* `Posets.AddsNoSequences`: the quotient adds no new sequences of length less than d.
* `Posets.CoveredIteration`: a projection of a product which keeps the second coordinate.
* `Posets.FactorsUpToProjection`: below every condition C is a projection of the product of a
  <a-closed partial ordering and one with the a-c.c.
* `Posets.NonzeroElement`: the nonzero elements of a complete Boolean algebra, as a partial
  ordering.

## Main results

* `ElementName.choose`, `ElementName.choose_mono` and `ElementName.choose_below`: the mixing lemma.
* `Posets.Projection.HasDenseImage.safe` and `Posets.Projection.HasDenseImage.cc`: the regularity of
  d, and the d-c.c., pass from F to P along a projection with a dense image.
* `Posets.exists_name_above`: if d is preserved, then fewer than d names for ordinals below d have a
  name as a strict upper bound.
* `Posets.FactorsUpToProjection.preservesRegular`, `Posets.preservesRegular_succ`: a partial
  ordering preserves the regularity of the cardinals at which it factors, and that of the successor
  of a singular limit of such cardinals.
* `Posets.addsNoSequences_of_cover`, `Posets.CoveredIteration.addsNoSequences`: Easton's lemma for
  quotients.
-/

@[expose] public section

open Cardinal Set Order TauCeti.Forcing
universe u v
noncomputable section

namespace TreeProperty

/-- The canonical map of a partial ordering into its completion. -/
abbrev toCompletion (H : Type u) [Preorder H] : CompletionMap H (RegularCompletion H) :=
  regularCompletionMap

/-! ### Names for elements of a ground model set

A name is given by its decisions. We can apply a function to the value of a name
(`ElementName.map`), and we can take the value of a family of names at an index which is itself
given by a name (`ElementName.bind`). `ElementName.choose` and its variants are the mixing lemma.
-/

section
variable {C X Y I : Type u} [Preorder C]

/-- A C-name for an element of the ground model set X. We read `read c x` as "c decides that the
value is x". The decision is kept by extensions, there is at most one value at each condition, and
every condition has an extension which decides a value. -/
structure ElementName (C X : Type u) [Preorder C] where
  read : C → X → Prop
  mono : ∀ {c r x}, r ≤ c → read c x → read r x
  unique : ∀ {c x y}, read c x → read c y → x = y
  dense : ∀ c, ∃ r ≤ c, ∃ x, read r x

namespace ElementName

/-- The canonical name for the element x. -/
def const (C : Type u) [Preorder C] (x : X) : ElementName C X where
  read _ y := y = x
  mono _ h := h
  unique h k := h.trans k.symm
  dense c := ⟨c, le_rfl, x, rfl⟩

/-- The name for f x, where m is a name for x. -/
def map (m : ElementName C X) (f : X → Y) : ElementName C Y where
  read c y := ∃ x, m.read c x ∧ f x = y
  mono := by
    rintro _ _ _ h ⟨x, hx, rfl⟩
    exact ⟨x, m.mono h hx, rfl⟩
  unique := by
    rintro _ _ _ ⟨x, hx, rfl⟩ ⟨y, hy, rfl⟩
    exact congrArg f (m.unique hx hy)
  dense c := by
    obtain ⟨r, h, x, hx⟩ := m.dense c
    exact ⟨r, h, _, x, hx, rfl⟩

/-- The value of the family f of names at the index which is named by m. -/
def bind (m : ElementName C X) (f : X → ElementName C Y) : ElementName C Y where
  read c y := ∃ x, m.read c x ∧ (f x).read c y
  mono := by
    rintro _ _ _ h ⟨x, hx, k⟩
    exact ⟨x, m.mono h hx, (f x).mono h k⟩
  unique := by
    rintro _ _ _ ⟨x, hx, k⟩ ⟨y, hy, l⟩
    have := m.unique hx hy
    subst y
    exact (f x).unique k l
  dense c := by
    obtain ⟨r, h, x, hx⟩ := m.dense c
    obtain ⟨s, k, y, hy⟩ := (f x).dense r
    exact ⟨s, k.trans h, y, x, m.mono k hx, hy⟩

/-- The mixing lemma. Suppose that below every condition there are a condition r and a value x with
R r x. Then there is a name such that every decision `read c x` is supported by a condition r ≥ c
with R r x. -/
theorem choose (R : C → X → Prop) (d : ∀ c, ∃ r ≤ c, ∃ x, R r x) :
    ∃ m : ElementName C X, ∀ c x, m.read c x → ∃ r, c ≤ r ∧ R r x := by
  have dense : IsCoinitial {r | ∃ x, R r x} := by
    intro c
    obtain ⟨r, h, k⟩ := d c
    exact ⟨r, k, h⟩
  -- We fix one value for each member of a maximal antichain of conditions at which a value is
  -- proposed.
  obtain ⟨A, sub, maximal⟩ := exists_isMaxAntichain_subset dense
  choose f hf using fun r : A ↦ (show ∃ x, R r.val x from sub r.property)
  let m : ElementName C X := {
    read c x := ∃ r : A, c ≤ r.val ∧ f r = x
    mono := by
      rintro _ _ _ le ⟨r, h, e⟩
      exact ⟨r, le.trans h, e⟩
    unique := by
      rintro c _ _ ⟨r, h, rfl⟩ ⟨s, k, rfl⟩
      exact congrArg f (Subtype.ext (maximal.isAntichain.eq r.property s.property ⟨c, h, k⟩))
    dense := by
      intro c
      obtain ⟨r, hr, s, hs, h⟩ := (isMaxAntichain_iff.mp maximal).2 c
      exact ⟨s, hs, _, ⟨r, hr⟩, h, rfl⟩ }
  refine ⟨m, ?_⟩
  rintro c x ⟨r, h, rfl⟩
  exact ⟨r, h, hf r⟩

/-- Mixing for a property R which is kept by extensions: there is a name all of whose decisions have
the property. -/
theorem choose_mono (R : C → X → Prop) (d : ∀ c, ∃ r ≤ c, ∃ x, R r x)
    (mono : ∀ {c r x}, r ≤ c → R c x → R r x) :
    ∃ m : ElementName C X, ∀ c x, m.read c x → R c x := by
  obtain ⟨m, h⟩ := ElementName.choose R d
  refine ⟨m, fun c x k ↦ ?_⟩
  obtain ⟨r, le, hr⟩ := h c x k
  exact mono le hr

/-- Mixing below a condition p, for a property R which is kept by extensions: if values with the
property R can be found densely below p, then some name has this property at all conditions below p.
-/
theorem choose_below (p : C) (R : C → X → Prop) (d : ∀ c ≤ p, ∃ r ≤ c, ∃ x, R r x)
    (mono : ∀ {c r x}, r ≤ c → R c x → R r x) :
    ∃ m : ElementName C X, ∀ c ≤ p, ∀ x, m.read c x → R c x := by
  -- Every value is acceptable at conditions which are incompatible with p.
  let A (c : C) (x : X) := c ≤ p → R c x
  let F (c : C) (x : X) := ∀ r ≤ c, A r x
  have dense : ∀ c, ∃ r ≤ c, ∃ x, F r x := by
    intro c
    by_cases h : ∃ r ≤ c, r ≤ p
    · obtain ⟨r, hr, k⟩ := h
      obtain ⟨v, hv, x, hx⟩ := d r k
      exact ⟨v, hv.trans hr, x, fun _ le _ ↦ mono le hx⟩
    obtain ⟨_, _, x, _⟩ := d p le_rfl
    exact ⟨c, le_rfl, x, fun r le k ↦ (h ⟨r, le, k⟩).elim⟩
  obtain ⟨m, hm⟩ := ElementName.choose F dense
  refine ⟨m, fun c le x h ↦ ?_⟩
  obtain ⟨r, hr, k⟩ := hm c x h
  exact k _ hr le

end ElementName

/-- Let R and S be kept by extensions. If no condition has both properties, then the two events are
disjoint. -/
theorem event_disjoint {B : Type u} [CompleteBooleanAlgebra B] (b : CompletionMap C B)
    {R S : C → Prop} (mr : ∀ {c w}, w ≤ c → R c → R w) (ms : ∀ {c w}, w ≤ c → S c → S w)
    (disj : ∀ c, R c → S c → False) : event b R ⊓ event b S = ⊥ := by
  by_contra ne
  obtain ⟨p, hp⟩ := b.exists_le ne
  obtain ⟨q, hq, h⟩ := (event_iff b R mr p).mp (hp.trans inf_le_left) p le_rfl
  obtain ⟨r, hr, k⟩ := (event_iff b S ms p).mp (hp.trans inf_le_right) q hq
  exact disj r (mr hr h) k

/-- A family of names for elements of X gives a name for a function from the index set to X. -/
theorem ElementName.single {B : Type u} [CompleteBooleanAlgebra B] (b : CompletionMap C B)
    (m : I → ElementName C X) : IsSingleValued (fun i x ↦ event b fun c ↦ (m i).read c x) := by
  intro i x y ne
  exact event_disjoint b (fun le ↦ (m i).mono le) (fun le ↦ (m i).mono le)
    (fun _ h k ↦ ne ((m i).unique h k))

end

/-! ### Projections, and the preservation of regular cardinals

We compose projections and form their products. Suppose that the image of π : F → P is dense, so
that V^F is an extension of V^P. A name over P for a function can be read over F. If the function is
bounded in V^F, then it is bounded in V^P. Hence P preserves the regularity of d if F does.
-/

namespace Posets
variable {d : Cardinal.{u}} {C P D Q F : Type u} [Preorder C] [Preorder P] [Preorder Q] [Preorder F]

/-- Say that the partial ordering P preserves the regularity of d if and only if its completion
does. -/
abbrev PosetPreservesRegular (P : Type u) [Preorder P] (d : Cardinal.{u}) :=
  PreservesRegular (RegularCompletion P) d

/-- If one completion of P preserves the regularity of d, then so does every other one. -/
theorem _root_.TreeProperty.PreservesRegular.of_completionMap {A B : Type u}
    [CompleteBooleanAlgebra A] [CompleteBooleanAlgebra B] (h : PreservesRegular A d)
    (a : CompletionMap P A) (b : CompletionMap P B) : PreservesRegular B d := by
  intro I few f one
  let φ := b.orderIsoOfOrderIso a (.refl P)
  have e := h I few (fun i j ↦ φ (f i j)) fun i x y n ↦ by rw [← map_inf, one i x y n, map_bot]
  apply φ.injective
  simpa only [BoundedName, belowValue, map_iSup, map_iInf, map_compl', map_top] using e

namespace Projection

/-- Say that the projection π has a dense image if and only if below every condition of P there is
some π f. -/
def HasDenseImage (π : Projection F P) := ∀ p, ∃ f, π f ≤ p

/-- The product of two projections. -/
def prod (π : Projection F C) (ρ : Projection Q P) : Projection (F × Q) (C × P) where
  toFun z := (π z.1, ρ z.2)
  mono _ _ l := ⟨π.mono l.1, ρ.mono l.2⟩
  lift := by
    rintro ⟨v, w⟩ ⟨p, q⟩ le
    obtain ⟨v', h, u⟩ := π.lift v p le.1
    obtain ⟨w', g, t⟩ := ρ.lift w q le.2
    exact ⟨(v', w'), ⟨h, g⟩, u, t⟩

/-- The identity as a projection. -/
def refl (F : Type u) [Preorder F] : Projection F F where
  toFun := id
  mono := monotone_id
  lift _ p le := ⟨p, le, le_rfl⟩

/-- The composition of two projections, first π and then ρ. -/
def comp (π : Projection F C) (ρ : Projection C P) : Projection F P where
  toFun f := ρ (π f)
  mono := ρ.mono.comp π.mono
  lift := by
    intro f p h
    obtain ⟨q, hq, k⟩ := ρ.lift _ _ h
    obtain ⟨g, hg, l⟩ := π.lift _ _ hq
    exact ⟨g, hg, (ρ.mono l).trans k⟩

/-- A composition of projections with dense images has a dense image. -/
theorem HasDenseImage.comp {π : Projection F C} {ρ : Projection C P} (h : π.HasDenseImage)
    (e : ρ.HasDenseImage) : (π.comp ρ).HasDenseImage := by
  intro p
  obtain ⟨c, hc⟩ := e p
  obtain ⟨v, hv⟩ := h c
  exact ⟨v, (ρ.mono hv).trans hc⟩

/-- An isomorphism of partial orderings as a projection. -/
def _root_.TreeProperty.Posets.projectionOfIso (e : F ≃o P) : Projection F P where
  toFun := e
  mono := e.monotone
  lift _ p h :=
    ⟨e.symm p, (e.symm.monotone h).trans_eq (e.symm_apply_apply _), (e.apply_symm_apply p).le⟩

/-- An isomorphism has a dense image. -/
theorem _root_.TreeProperty.Posets.iso_onto (e : F ≃o P) : (projectionOfIso e).HasDenseImage :=
  fun p ↦ ⟨e.symm p, (e.apply_symm_apply _).le⟩

/-- A product of projections with dense images has a dense image. -/
theorem _root_.TreeProperty.Iterations.dense_image_prod {π : Projection F C} {ρ : Projection Q P}
    (h : π.HasDenseImage) (e : ρ.HasDenseImage) : (π.prod ρ).HasDenseImage := fun x ↦
  let ⟨f, a⟩ := h x.1
  let ⟨q, b⟩ := e x.2
  ⟨(f, q), a, b⟩

/-- The projection of a product to its first factor. -/
def fst (F P : Type u) [Preorder F] [Preorder P] : Projection (F × P) F where
  toFun := Prod.fst
  mono _ _ l := l.1
  lift f p le := ⟨(p, f.2), ⟨le, le_rfl⟩, le_rfl⟩

/-- A name over P, read over F along a projection. -/
def pullName (π : Projection F P) (m : ElementName P D) : ElementName F D where
  read v := m.read (π v)
  mono l := m.mono (π.mono l)
  unique := m.unique
  dense := by
    intro v
    obtain ⟨p, hp, x, hx⟩ := m.dense (π v)
    obtain ⟨w, hw, k⟩ := π.lift _ _ hp
    exact ⟨w, hw, x, m.mono k hx⟩

variable {π : Projection F P}

/-- If F preserves the regularity of d and projects to a dense subset of P, then P preserves the
regularity of d. -/
theorem HasDenseImage.safe (h : π.HasDenseImage) (reg : PosetPreservesRegular F d) :
    PosetPreservesRegular P d := by
  let b := toCompletion F
  let c := toCompletion P
  intro I few m single
  -- We read the name m over F. Here g i j is the Boolean value of the statement that the
  -- image of some condition of the generic filter forces m i j. By hypothesis g is bounded.
  let g (i : I) (j : Idx d) := event b fun f ↦ c (π f) ≤ m i j
  have one : IsSingleValued g := by
    intro i x y ne
    exact event_disjoint b
      (fun l k ↦ (c.monotone (π.mono l)).trans k) (fun l k ↦ (c.monotone (π.mono l)).trans k)
      (fun f k l ↦ c.ne_bot _ (le_bot_iff.mp ((le_inf k l).trans_eq (single i x y ne))))
  have sup := reg I few g one
  apply top_unique
  refine c.le_of_forall_le_imp_le fun p _ ↦ c.le_of_forall_le_exists_le ?_
  intro q _
  obtain ⟨v, hv⟩ := h q
  obtain ⟨w, hw, j, hj⟩ := exists_le_component b (belowValue g) (le_top.trans sup.ge : b v ≤ _)
  -- Claim. If a condition of F decides a bound j for g, then its image forces the same bound
  -- for m. For otherwise some extension would force a value which is not below j.
  refine ⟨π w, (π.mono hw).trans hv, le_iSup_of_le j ?_⟩
  refine le_iInf fun i ↦ le_iInf fun y ↦ le_iInf fun le ↦
    le_compl_iff_disjoint_right.mpr (disjoint_iff.mpr ?_)
  by_contra ne
  obtain ⟨r, hr, e⟩ := c.exists_le_apply_le_of_inf_ne_bot ne
  obtain ⟨f, hf, k⟩ := π.lift _ _ hr
  have live : b f ≤ g i y := event_of b ((c.monotone k).trans e)
  have off := (b.monotone hf).trans (hj.trans (bound_at g i le))
  exact b.ne_bot _ (le_bot_iff.mp ((le_inf off live).trans_eq (compl_inf_self _)))

end Projection

end Posets

/-! ### Factoring up to projection

Suppose that a partial ordering is the product of a <a-closed one and one with the a-c.c., where a
is a regular cardinal. By Easton's lemma fewer than a names have, below some condition, fewer than a
possible values. This statement goes down along projections. So it suffices that below each of its
conditions the partial ordering C is the *projection* of such a product, and this is what we can
hope for from an iteration, by term forcing. We say in this case that C factors at a, up to
projection. Often another partial ordering P stands beside C; then we require that the product of P
with the second factor has the a-c.c.

It follows that C preserves the regularity of a. If C factors at cofinally many cardinals below a
singular cardinal μ, then it preserves the regularity of μ⁺.
-/

namespace Posets
variable {a d μ : Cardinal.{u}} {C D I P Q T B : Type u} [Preorder C] [Preorder P] [Preorder Q]
    [CompleteBooleanAlgebra B]

/-- Say that C factors at the regular cardinal a, up to projection and beside P, if and only if for
every condition c of C there is a projection to C from a product G × L which takes a value below c,
where G is <a-closed and L × P has the a-c.c. -/
structure FactorsUpToProjection (a : Cardinal.{u}) (C P : Type u) [Preorder C] [Preorder P] :
    Prop where
  reg : a.IsRegular
  cover : ∀ c : C, ∃ (G L : Type u) (_ : Preorder G) (_ : Preorder L),
    IsLtClosed.{u, u} a G ∧ ChainCondition a (L × P) ∧ ∃ π : Projection (G × L) C, ∃ z, π z ≤ c

/-- Suppose that C factors at a beside P, that Q is <a-closed, and that T has fewer than a elements.
Let R be a property of conditions, of elements t of T and of elements of D which is inherited by
extensions. Then below every pair (c₀,q₀) there are a pair (c,q) and a set A of fewer than a
elements of D such that the following is true. If an extension of c, an extension of q, and a
condition p of P have the property for t and some element of D, then further extensions in C and P
have it, together with q, for t and an element of A. -/
theorem compress_cover (H : FactorsUpToProjection a C P) (cq : IsLtClosed.{u, u} a Q)
    (small : #T < a) (R : C → Q → P → T → D → Prop)
    (mono : ∀ {c r q s p v t x}, r ≤ c → s ≤ q → v ≤ p → R c q p t x → R r s v t x) (c₀ : C)
    (q₀ : Q) :
    ∃ c ≤ c₀, ∃ q ≤ q₀, ∃ A : Set D, #A < a ∧ ∀ r ≤ c, ∀ s ≤ q, ∀ p t y, R r s p t y →
      ∃ z ∈ A, ∃ r' ≤ r, ∃ v ≤ p, R r' q v t z := by
  obtain ⟨G, L, _, _, cg, cc, π, ⟨g, l⟩, h₀⟩ := H.cover c₀
  let S (b : G × Q) (k : L × P) (t : T) (x : D) := R (π (b.1, k.1)) b.2 k.2 t x
  obtain ⟨⟨g', q⟩, hb, A, few, h⟩ :=
    exists_few_values H.reg cc (closed_prod cg cq) small S (fun {b b' k _ _} le m ↦
    mono (π.mono (show (b'.1, k.1) ≤ (b.1, k.1) from ⟨le.1, le_rfl⟩)) le.2 le_rfl m) (g, q₀)
  refine ⟨π (g', l), (π.mono (show (g', l) ≤ (g, l) from ⟨hb.1, le_rfl⟩)).trans h₀,
    q, hb.2, A, few, ?_⟩
  intro r hr s hs p t y m
  obtain ⟨⟨g₂, l₂⟩, lo, hz⟩ := π.lift _ _ hr
  obtain ⟨z, hz', w, hw, v, vw, vp⟩ := h (g₂, s) ⟨lo.1, hs⟩ (l₂, p) t y (mono hz le_rfl le_rfl m)
  refine ⟨z, hz', π (g₂, v.1), (π.mono (show (g₂, v.1) ≤ (g₂, l₂) from ⟨le_rfl, vp.1⟩)).trans hz,
    v.2, vp.2, ?_⟩
  exact mono (π.mono (show (g₂, v.1) ≤ (g', w.1) from ⟨lo.1, vw.1⟩)) le_rfl vw.2 hw

/-- The partial ordering with one element is <a-closed. -/
theorem _root_.TreeProperty.OnePointPoset.unit_closed (a : Cardinal.{u}) :
    IsLtClosed.{u, u} a PUnit.{u+1} :=
  isLtClosed_iff.mpr fun _ _ _ _ _ _ _ ↦ ⟨⟨⟩, fun _ ↦ le_rfl⟩

/-- If a product has the a-c.c. and its second factor is nonempty, then the first factor has the
a-c.c. -/
theorem _root_.TreeProperty.ChainCondition.fst [Nonempty P] (cc : ChainCondition a (C × P)) :
    ChainCondition a C :=
  fun J f ac ↦ cc J (fun j ↦ (f j, Classical.arbitrary P)) fun i j ne ⟨r, h, k⟩ ↦
    ac i j ne ⟨r.1, h.1, k.1⟩

/-- The a-c.c. does not change if we add a trivial factor. -/
theorem _root_.TreeProperty.ChainCondition.prod_unit (cc : ChainCondition a C) :
    ChainCondition a (C × PUnit.{u+1}) :=
  fun J f ac ↦ cc J (fun j ↦ (f j).1) fun i j ne ⟨r, h, k⟩ ↦
    ac i j ne ⟨(r, ⟨⟩), ⟨h, le_rfl⟩, k, le_rfl⟩

namespace FactorsUpToProjection

/-- (Easton) For a regular a, the product of a <a-closed partial ordering and of one with the a-c.c.
factors at a. -/
theorem of_prod (reg : a.IsRegular) (cl : IsLtClosed.{u, u} a Q) (cc : ChainCondition a P) :
    FactorsUpToProjection a (Q × P) PUnit.{u+1} :=
  ⟨reg, fun c ↦ ⟨Q, P, _, _, cl, cc.prod_unit, .refl _, c, le_rfl⟩⟩

/-- For a regular a, a partial ordering with the a-c.c. factors at a. -/
theorem of_cc (reg : a.IsRegular) (cc : ChainCondition a C) :
    FactorsUpToProjection a C PUnit.{u+1} :=
  ⟨reg, fun c ↦ ⟨PUnit, C, _, _, OnePointPoset.unit_closed a, cc.prod_unit,
    projectionOfIso (.uniqueProd _ _), (⟨⟩, c), le_rfl⟩⟩

/-- Suppose that C factors at a, beside some nonempty partial ordering, and let fewer than a names
for ordinals below a regular cardinal d ≥ a be given. Then these names are forced to be bounded
below d. -/
theorem bounded (H : FactorsUpToProjection a C P) [Nonempty P] (m : CompletionMap C B)
    (short : #I < a) (target : d.IsRegular) (ad : a ≤ d) {f : I → Idx d → B}
    (one : IsSingleValued f) : BoundedName f := by
  refine top_unique (m.le_of_forall_le_imp_le fun _ _ ↦ m.le_of_forall_le_exists_le fun z _ ↦ ?_)
  -- Below some r ≤ z the names have fewer than a possible values. Let x be above all of them.
  obtain ⟨r, hr, _, _, A, small, hit⟩ := compress_cover (Q := PUnit.{u+1}) H
    (OnePointPoset.unit_closed a) short (fun c _ _ i x ↦ m c ≤ f i x)
    (fun l _ _ e ↦ (m.monotone l).trans e) z ⟨⟩
  obtain ⟨x, above⟩ := exists_strict_bound target (small.trans_le ad) Subtype.val
  refine ⟨r, hr, le_iSup_of_le x (le_iInf fun i ↦ le_iInf fun y ↦ le_iInf fun h ↦
    le_compl_iff_disjoint_right.mpr (disjoint_iff.mpr (by_contra fun ne ↦ ?_)))⟩
  -- Suppose that some extension decides that the i-th name has a value y ≥ x. Then a further
  -- extension gives it a value in A, a contradiction.
  obtain ⟨w, hw, hy⟩ := m.exists_le_apply_le_of_inf_ne_bot ne
  obtain ⟨y', hy', w', l, _, _, k⟩ := hit w hw ⟨⟩ le_rfl (Classical.arbitrary P) i y hy
  have e : y = y' := by_contra fun n ↦ m.ne_bot _ (le_bot_iff.mp
    ((le_inf ((m.monotone l).trans hy) k).trans_eq (one i y y' n)))
  exact (above ⟨y, e ▸ hy'⟩).not_ge h

/-- If C factors at a, then it preserves the regularity of a. -/
theorem preservesRegular (H : FactorsUpToProjection a C P) [Nonempty P] :
    PosetPreservesRegular C a :=
  fun _ few _ one ↦ H.bounded (toCompletion C) few H.reg le_rfl one

/-- The same is true for every algebra in which C is dense. -/
theorem isRegular (H : FactorsUpToProjection a C P) [Nonempty P] (m : CompletionMap C B) :
    PreservesRegular B a :=
  fun _ few _ one ↦ H.bounded m few H.reg le_rfl one

/-- If C factors at a, then so does every partial ordering to which C projects with a dense image.
-/
theorem down {C' : Type u} [Preorder C'] (H : FactorsUpToProjection a C P) (π : Projection C C')
    (on : π.HasDenseImage) : FactorsUpToProjection a C' P := by
  refine ⟨H.reg, fun c ↦ ?_⟩
  obtain ⟨d, e⟩ := on c
  obtain ⟨G, L, _, _, cl, cc, σ, z, k⟩ := H.cover d
  exact ⟨G, L, _, _, cl, cc, σ.comp π, z, (π.mono k).trans e⟩

end FactorsUpToProjection

/-- If C factors at cofinally many cardinals below the singular cardinal μ, then it preserves the
regularity of μ⁺. -/
theorem preservesRegular_succ (inf : ℵ₀ ≤ μ) (sing : μ.ord.cof < μ)
    (cuts : ∀ w < μ, ∃ a, w < a ∧ a ≤ μ ∧ FactorsUpToProjection a C PUnit.{u+1}) :
    PosetPreservesRegular C (succ μ) :=
  preserves_regular_succ inf sing fun _ few _ one ↦
    let ⟨_, wa, am, H⟩ := cuts _ few
    H.bounded (toCompletion C) wa (isRegular_succ inf) (am.trans (le_succ _)) one

/-- (Easton) Let a be regular, let Q be <a-closed, and let P have the a-c.c. Then the product Q × P
preserves the regularity of a. -/
theorem closed_safe (cl : IsLtClosed.{u, u} a Q) (reg : a.IsRegular) (cc : ChainCondition a P) :
    PosetPreservesRegular (Q × P) a :=
  (FactorsUpToProjection.of_prod reg cl cc).preservesRegular

end Posets

/-! ### Upper bounds for names of ordinals

Suppose that C preserves the regularity of d. Then in V^C fewer than d ordinals below d have an
upper bound below d. We need this for names, and also the upper bound is given by a name.
-/

namespace Posets
variable {d : Cardinal.{u}} {C I : Type u} [Preorder C]

/-- If C preserves the regularity of d, then fewer than d names for ordinals below d have a strict
upper bound, which is given by a name. -/
theorem exists_name_above (reg : PosetPreservesRegular C d) (few : #I < d)
    (m : I → ElementName C (Idx d)) :
    ∃ n : ElementName C (Idx d), ∀ i p x y, (m i).read p x → n.read p y → x < y := by
  let b := toCompletion C
  let f (i : I) (x : Idx d) := event b fun p ↦ (m i).read p x
  have k := reg _ few f (ElementName.single b m)
  let E (p : C) (x : Idx d) := b p ≤ belowValue f x
  have dense (p : C) : ∃ q ≤ p, ∃ x, E q x :=
    exists_le_component b (belowValue f) (le_top.trans k.ge : b p ≤ _)
  obtain ⟨n, hn⟩ := ElementName.choose_mono E dense (fun l h ↦ (b.monotone l).trans h)
  refine ⟨n, ?_⟩
  intro i p x y a e
  by_contra! le
  have hit : b p ≤ f i x := event_of b a
  have off := (hn p y e).trans (bound_at f i le)
  exact b.ne_bot _ (le_bot_iff.mp ((le_inf hit off).trans_eq (inf_compl_eq_bot)))

end Posets

/-! ### Quotients which add no short sequences

We define `AddsNoSequences`, the statement that a quotient adds no new sequences of length less than
d. The theorem of this section is a recursion in which we choose names one after the other, always
above all ordinals which have been used before.
-/

namespace Posets
variable {d : Cardinal.{u}} {C E I X : Type u} [Preorder C] [Preorder E] {π : Projection E C}

/-- Say that the quotient E/C adds no new sequences of length less than d, with values in the ground
model, if and only if the following holds. For every family of fewer than d names f i over E there
are, below any condition, a condition r and names g i over C such that f i and g i have the same
value below r, wherever both are decided. If C has only one element, then this says that E adds no
new sequences of length less than d to the ground model. -/
def AddsNoSequences (π : Projection E C) (d : Cardinal.{u}) :=
  ∀ (I X : Type u), #I < d → ∀ (f : I → ElementName E X) (s : E),
    ∃ r ≤ s, ∃ g : I → ElementName C X, ∀ i t, t ≤ r →
      ∀ x y, (f i).read t x → (g i).read (π t) y → x = y

/-- Let E preserve the regularity of d, let I be a well-ordering of size less than d, and let
`low x` and `high x` be ordinals below d which belong to x. Suppose that below a given condition and
for every ordinal i, densely many conditions s have an element x with `holds s x` and `i < low x`,
where `holds` is kept by extensions. Then there is a sequence, indexed by I, of names for such
elements, in which `high x < low y` whenever the value x comes earlier than the value y. -/
theorem high_sequence [LinearOrder I] [WellFoundedLT I] (safe : PosetPreservesRegular E d)
    (few : #I < d) (base : E) (low high : X → Idx d) (holds : E → X → Prop)
    (keep : ∀ {r s x}, s ≤ r → holds r x → holds s x)
    (dense : ∀ r ≤ base, ∀ i, ∃ s ≤ r, ∃ x, i < low x ∧ holds s x) :
    ∃ f : I → ElementName E X, (∀ i r x, r ≤ base → (f i).read r x → holds r x) ∧
      ∀ i j, i < j → ∀ r x y, r ≤ base → (f i).read r x →
      (f j).read r y → high x < low y := by
  -- We use recursion along I. The requirement on the name m at stage i is this: below the
  -- given condition all its values x satisfy `holds r x`, and `low x` is above `high y` for the
  -- values y of all earlier names.
  let goal (i : I) (g : ∀ j, j < i → ElementName E X) (m : ElementName E X) :=
    ∀ r ≤ base, ∀ x, m.read r x → holds r x ∧
      ∀ j, ∀ h : j < i, ∀ y, (g j h).read r y → high y < low x
  have can (i : I) (g : ∀ j, j < i → ElementName E X) : ∃ m, goal i g m := by
    -- By the last section there is a name n which bounds `high y` for the values y of all
    -- earlier names. Below every condition we find an element x with `low x` above n, and we
    -- mix these elements to one name.
    obtain ⟨n, hn⟩ :=
      exists_name_above safe ((mk_set_le (Iio i)).trans_lt few) (fun j ↦ (g _ j.2).map high)
    let A (r : E) (x : X) := holds r x ∧ ∃ v, n.read r v ∧ v < low x
    have make (r : E) (hr : r ≤ base) : ∃ s ≤ r, ∃ x, A s x := by
      obtain ⟨t, ht, v, k⟩ := n.dense r
      obtain ⟨s, hs, x, z, a⟩ := dense t (ht.trans hr) v
      exact ⟨s, hs.trans ht, x, a, v, n.mono hs k, z⟩
    obtain ⟨m, hm⟩ := ElementName.choose_below base A make (by
      rintro _ _ _ l ⟨a, v, k, b⟩
      exact ⟨keep l a, v, n.mono l k, b⟩)
    refine ⟨m, fun r hr x h ↦ ?_⟩
    obtain ⟨a, v, k, b⟩ := hm _ hr x h
    exact ⟨a, fun j l y hy ↦ (hn ⟨j, l⟩ r _ v ⟨y, hy, rfl⟩ k).trans b⟩
  choose step hstep using can
  -- This finishes the step of the recursion.
  let f := wellFounded_lt.fix (C := fun _ : I ↦ ElementName E X) step
  have hf (i : I) : goal i (fun j _ ↦ f j) (f i) := by
    have eq : f i = step i (fun j _ ↦ f j) := WellFounded.fix_eq _ step i
    rw [eq]
    exact hstep _ _
  exact ⟨f, fun i r x k h ↦ (hf i _ k x h).1, fun i j l r x y k h e ↦ (hf j _ k _ e).2 i l x h⟩

end Posets

/-! ### The nonzero elements of a Boolean algebra

The nonzero elements of a complete Boolean algebra B form a partial ordering whose completion is B.
-/

namespace Posets

/-- The nonzero elements of a complete Boolean algebra, as a partial ordering. -/
abbrev NonzeroElement (B : Type u) [CompleteBooleanAlgebra B] := {v : B // v ≠ ⊥}

namespace NonzeroElement

/-- The inclusion of the nonzero elements is a completion map. -/
def inclusionMap (B : Type u) [CompleteBooleanAlgebra B] : CompletionMap (NonzeroElement B) B where
  toFun := Subtype.val
  monotone' _ _ h := h
  ne_bot' x := x.property
  exists_le_le_of_inf_ne_bot' _ _ n := ⟨⟨_, n⟩, inf_le_left, inf_le_right⟩
  exists_le' x n := ⟨⟨x, n⟩, le_rfl⟩

end NonzeroElement

end Posets

/-! ### Projections of a product

A partial ordering F is often the image of a product Q × P in which only the Q-coordinate loses
information. The structure `CoveredIteration` records the projection and the way back from F to P.
-/

namespace Posets
variable {e d : Cardinal.{u}} {P Q F : Type u} [Preorder P] [Preorder Q] [Preorder F]

/-- The partial ordering F is a projection of the product Q × P, and the coordinate in P can be
recovered by the projection `restrict` from F to P. A two-step iteration P ∗ Q̇ is of this kind,
where Q is the term forcing for Q̇. -/
structure CoveredIteration (Q P F : Type u) [Preorder Q] [Preorder P] [Preorder F] where
  onto : Projection (Q × P) F
  dense : onto.HasDenseImage
  restrict : Projection F P
  /-- We go from the product to F and then to P, and find the second coordinate. -/
  exactLow : ∀ q p, restrict (onto (q, p)) = p

/-- The partial orderings P and F may be replaced by isomorphic ones. -/
def CoveredIteration.congr {A G : Type u} [Preorder A] [Preorder G]
    (E : CoveredIteration Q P F) (e : A ≃o P) (f : G ≃o F) : CoveredIteration Q A G where
  onto := ((Projection.refl Q).prod (projectionOfIso e)).comp
    (E.onto.comp (projectionOfIso f.symm))
  dense := (Iterations.dense_image_prod (fun z ↦ ⟨z, le_rfl⟩) (iso_onto e)).comp
    (E.dense.comp (iso_onto f.symm))
  restrict := ((projectionOfIso f).comp E.restrict).comp (projectionOfIso e.symm)
  exactLow q p := by
    change e.symm (E.restrict (f (f.symm (E.onto (q, e p))))) = p
    rw [f.apply_symm_apply, E.exactLow, e.symm_apply_apply]

/-- If F has the d-c.c. and projects to a dense subset of P, then P has the d-c.c. -/
theorem Projection.HasDenseImage.cc {π : Projection F P} (h : π.HasDenseImage)
    (e : ChainCondition d F) : ChainCondition d P := by
  intro I f inc
  choose g hg using fun i ↦ h (f i)
  apply e I g
  rintro i j ne ⟨t, l, k⟩
  exact inc _ _ ne ⟨π t, (π.mono l).trans (hg i), (π.mono k).trans (hg j)⟩

end Posets

/-! ### Easton's lemma for quotients

Let π be a projection from E to S, and let σ be a projection from a product G × L to E, where G is
<d-closed and L has the d-c.c. We suppose that two conditions σ(q,p) and σ(q,p') with the same first
coordinate differ only as far as S is concerned: if t extends the first one, and if π(t) is below
the projection of the second one, then t is compatible with the second one. Let f be an E-name which
is decided at σ(q,p) for densely many p. Then f can be read as an S-name below q, since for a given
condition of S it does not matter which p we use. By Easton's lemma there is such a q for fewer than
d names at the same time. So E/S adds no new sequences of length less than d.

In most applications F is a projection of Q × P which keeps the coordinate in P, as above. If Q is
<d-closed and P factors at d, then F/P adds no new sequences of length less than d.
-/

namespace Posets
variable {d : Cardinal.{u}} {F P Q : Type u} [Preorder F] [Preorder P] [Preorder Q]

/-- (Easton) Let d be regular, and let π be a projection from E to S. Suppose that below every
condition E is a projection of a product G × L, where G is <d-closed, L has the d-c.c., and two
conditions with the same coordinate in G differ only as far as S is concerned. Then E/S adds no new
sequences of length less than d. -/
theorem addsNoSequences_of_cover {E S : Type u} [Preorder E] [Preorder S] (π : Projection E S)
    (reg : d.IsRegular)
    (cov : ∀ s : E, ∃ (G L : Type u) (_ : Preorder G) (_ : Preorder L) (σ : Projection (G × L) E)
      (z : G × L), σ z ≤ s ∧ IsLtClosed.{u, u} d G ∧ ChainCondition d L ∧
        ∀ q p p' t, t ≤ σ (q, p) → π t ≤ π (σ (q, p')) → ∃ r ≤ t, r ≤ σ (q, p')) :
    AddsNoSequences π d := by
  intro J X small f s
  obtain ⟨G, L, _, _, σ, z, hs, cl, cc, fixed⟩ := cov s
  -- By Easton's lemma there is an extension q in G such that every name f i is decided at σ(q,p)
  -- for densely many p.
  obtain ⟨q, hq, many⟩ := easton_lemma reg cc cl small (fun q p i ↦ ∃ x, (f i).read (σ (q, p)) x)
    (fun l k ⟨x, h⟩ ↦ ⟨x, (f _).mono (σ.mono ⟨l, k⟩) h⟩) z.1 fun q _ p i ↦ by
      obtain ⟨t, l, x, h⟩ := (f i).dense (σ (q, p))
      obtain ⟨u, k, m⟩ := σ.lift (q, p) t l
      exact ⟨u.1, k.1, u.2, k.2, x, (f i).mono m h⟩
  -- A condition w of S decides the value x if f i has no other value at conditions below some
  -- σ(q,p) whose projection is below w.
  choose g hg using fun i ↦ ElementName.choose_mono
    (fun w x ↦ ∀ p, ∀ r ≤ σ (q, p), π r ≤ w → ∀ a, (f i).read r a → a = x) (fun w ↦ by
      by_cases h : ∃ v ≤ w, ∃ p, v ≤ π (σ (q, p))
      · obtain ⟨v, vw, p, vp⟩ := h
        obtain ⟨r, l, k⟩ := (σ.comp π).lift (q, p) v vp
        obtain ⟨p₁, h₁, x, hx⟩ := many r.2 i
        refine ⟨π (σ (r.1, p₁)), ((σ.comp π).mono (show (r.1, p₁) ≤ r from ⟨le_rfl, h₁⟩)).trans
          (k.trans vw), x, fun p' t ht tw a ha ↦ ?_⟩
        obtain ⟨t', l₁, l₂⟩ := fixed q p' p₁ t ht (tw.trans
          ((σ.comp π).mono (show (r.1, p₁) ≤ (q, p₁) from ⟨l.1, le_rfl⟩)))
        exact (f i).unique ((f i).mono l₁ ha) ((f i).mono l₂ hx)
      obtain ⟨_, _, x, _⟩ := (f i).dense s
      exact ⟨w, le_rfl, x, fun p r hr hw ↦ (h ⟨_, hw, p, π.mono hr⟩).elim⟩)
    fun l h p r hr hw ↦ h p r hr (hw.trans l)
  exact ⟨σ (q, z.2), (σ.mono (show (q, z.2) ≤ z from ⟨hq, le_rfl⟩)).trans hs, g,
    fun i r hr a b ha hb ↦ hg i _ b hb z.2 r hr le_rfl a ha⟩

/-- (Easton) Let F be a projection of Q × P which keeps the coordinate in P. If Q is <d-closed and P
factors at d, then F adds no new sequences of length less than d to V^P. -/
theorem CoveredIteration.addsNoSequences {T : Type u} [Preorder T] [Nonempty T]
    (Z : CoveredIteration Q P F) (cl : IsLtClosed.{u, u} d Q) (H : FactorsUpToProjection d P T) :
    AddsNoSequences Z.restrict d := by
  refine addsNoSequences_of_cover _ H.reg fun s ↦ ?_
  obtain ⟨⟨q, p⟩, hs⟩ := Z.dense s
  obtain ⟨G, L, _, _, cl', cc, ρ, ⟨g, l⟩, hp⟩ := H.cover p
  refine ⟨Q × G, L, _, _, ((projectionOfIso (OrderIso.prodAssoc Q G L)).comp
    ((Projection.refl Q).prod ρ)).comp Z.onto, ((q, g), l),
    (Z.onto.mono (show (q, ρ (g, l)) ≤ (q, p) from ⟨le_rfl, hp⟩)).trans hs, closed_prod cl cl',
    cc.fst, fun ⟨q, g⟩ l l' t ht h ↦ ?_⟩
  -- Let t extend the image of (q,p), where p is the image of (g,l), and let its projection be below
  -- p', the image of (g,l'). Then some extension of t is the image of a pair (q₁,p₁) below (q,p'),
  -- since p₁ can be recovered from this extension.
  obtain ⟨⟨q₁, p₁⟩, hq, k⟩ := Z.onto.lift (q, ρ (g, l)) t ht
  have := (Z.restrict.mono k).trans (h.trans_eq (Z.exactLow q (ρ (g, l'))))
  exact ⟨_, k, Z.onto.mono ⟨hq.1, (Z.exactLow q₁ p₁).ge.trans this⟩⟩

end Posets

end TreeProperty
