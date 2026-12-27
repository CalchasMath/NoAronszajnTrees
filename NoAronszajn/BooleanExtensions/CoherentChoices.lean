module

public import NoAronszajn.BooleanExtensions.SystemsInExtensions
public import NoAronszajn.BooleanModels.Goodness

/-!
# Coherent choices, and good pairs

Let C be centered over B by few filters. In the preceding chapter we started from a tree in V^C, and
we found a filter F_t, a label, and cofinally many levels such that the nodes with this label on
these levels are pairwise related, but only in the opinion of F_t. What we want is a cofinal branch
in V^C. What could go wrong? An element of C which belongs to F_t will in general belong to other
filters as well, and these need not contain the relations in which we are interested. A condition of
C forces a relation only if every filter to which it belongs contains this relation.

Let us write X i j for the statement that the nodes on the levels i and j are related; it is an
element of C. We are looking for elements y_i of F_t, for cofinally many i, such that y_i ⊓ y_j
forces X i j. If we have them, then a density argument shows that a generic filter for C contains
cofinally many of the y_i, and these i give the branch.

**The idea.** We choose, in V^B, for each level i a set G_i of filters which are to be *trusted* at
i, and we want two things. First, if a filter is trusted at i and at j, then it contains X i j.
Secondly, a finite amount of information guarantees that a filter is trusted at i: there is a finite
list of statements X k l such that every filter which contains all of them belongs to G_i. Suppose
that we have such sets. The filter F_t contains all the statements X k l, for the levels k, l in
question. So it contains the meet y_i of the finitely many statements on the list for i, and every
filter which contains y_i is trusted at i. Hence a filter which contains y_i and y_j contains X i j,
and this is what we wanted.

The existence of such sets G_i is a principle about V^B which has nothing to do with filters. We are
given a set J with fewer than τ elements and, for every x in J, a relation on the ordinals below d
which is tree-like: two ordinals which are both below a third one are comparable. *Coherent choices*
are sets G_i of elements of J, for all i from some point on, such that i is below j in the sense of
x whenever i < j and x belongs to both G_i and G_j, and such that G_i contains every x which
satisfies a certain finite list of relations. In our application x is a filter and the relation is X
i j in the opinion of x. The principle was introduced in Forcing/BranchLemmas.

The upshot is the theorem on centered extensions, `Centering.treesVal_eq_top`. Let ℵ₀ ≤ τ < d, and
suppose that d is regular in V^B and that V^B has the tree property for systems and coherent choices
at (τ,d). Then in every extension which is centered over B by fewer than τ filters, the trees of
height d with levels of size at most τ have cofinal branches.

**Good pairs.** Suppose that a forcing has given the tree property to a regular cardinal d. What
should we remember about d, if we want to force further and never look into the first forcing again?
The tree property alone is too weak a memory: nothing tells us that the next forcing will respect
it. The theorem suggests that we remember the two principles. We say that (τ,d), where τ < d, is a
*good pair* in V^B if three things are true. Every set of size less than d is collapsed to τ. The
cardinal d is regular and remains so; hence d is the least cardinal of V^B above τ. And some partial
ordering whose completion is B has the tree property for systems and coherent choices at (τ,d). This
is the notion by which the parts of the proof communicate. Mitchell-type forcings at prepared
cardinals give us good pairs (PreparedCardinals), and good pairs are what we need in
BooleanExtensions/GoodLimits in order to see that an inverse limit has the tree property at d.

A remark for the reader. The argument with the filters will be needed once more at successors of
singular cardinals, and the central theorem `Centering.exists_amalgamatedBranch` is formulated in
such a way that it covers both cases. There are two complications. First, the branch in the opinion
of a filter and the coherent choices may be available only in the extension by a larger partial
ordering E, which projects to a partial ordering W with completion B. Then we find a branch only in
the extension by C and E together, that is, by their amalgamated product over B. Secondly, there may
be too many filters for a single application of coherent choices. We divide them into groups, make a
choice for each group, and need one element y_i of F_t which is good for all groups at the same
time. This looks harmless if the filters are complete enough. But they are complete only for
sequences in V^B, while the elements for the different groups are given by E-names, and so we have
to assume that such a sequence of names can be read in V^B. At a first reading one should take E to
be W itself, and one group which contains all filters. Then both complications disappear.

## Main definitions

* `CofinalSet.onNext`: relations between the elements of a cofinal set of ordinals, transferred to
  all ordinals.
* `ChoicesOn`: coherent choices on a cofinal set, for relations which are divided into groups.
* `Centering.Marked`: every filter which contains the element of a given condition for C is trusted
  at a.
* `Posets.AmalgamatedBranch`: a cofinal branch in the extension by an amalgamated product, through a
  tree in V^P.
* `Centering.IsGoodPair`: the pair (τ,d) is good in V^B.

## Main results

* `exists_choicesOn`: coherent choices for fewer than d groups of relations simultaneously.
* `Centering.exists_marked`, `Centering.exists_cofinal_marks`: marks occur at arbitrarily large
  ordinals, and below some pair of conditions they do so densely.
* `Centering.exists_amalgamatedBranch`: from a cofinal branch in the opinion of a single filter to a
  cofinal branch in the extension by the amalgamated product.
* `Centering.treesVal_eq_top`: the theorem on centered extensions.
-/

@[expose] public section

open Cardinal Set Order TauCeti.Forcing
universe u
noncomputable section

namespace TreeProperty
open Posets

/-! ### Choices on a cofinal set of levels

In our application the relations are of interest only on a cofinal set D of ordinals, namely on the
levels of the given branch, while coherent choices were defined for relations on all ordinals below
d. So we extend the relations: we compare i with j by comparing the next elements of D after i and
after j. In the finite list of relations which determines a set of the coherent choice we may also
replace every ordinal by the next element of D.
-/

namespace CofinalSet
variable {E J : Type u} [Preorder E] {d : Cardinal.{u}} {e₀ : E} (D : CofinalSet E d e₀)

/-- The condition q forces that u is the least element of D which is not less than i. -/
def IsNext (q : E) (i u : Idx d) : Prop :=
  i ≤ u ∧ D.live q u ∧ ∀ k, i ≤ k → k < u → ∀ r ≤ q, ¬D.live r k

namespace IsNext
variable {D} {q r : E} {i k u v : Idx d}

/-- What is forced by q is forced by every extension of q. -/
theorem mono (h : D.IsNext q i u) (l : r ≤ q) : D.IsNext r i u :=
  ⟨h.1, D.mono l h.2.1, fun k a b s hs ↦ h.2.2 k a b s (hs.trans l)⟩

/-- If i belongs to D, then it is the next element after itself. -/
theorem self (h : D.live q i) : D.IsNext q i i := ⟨le_rfl, h, fun _ a b ↦ (b.not_ge a).elim⟩

/-- If i ≤ k, then the next element after i is not greater than the next one after k. -/
theorem le (h : D.IsNext q i u) (h' : D.IsNext q k v) (ik : i ≤ k) : u ≤ v :=
  not_lt.mp fun n ↦ h.2.2 v (ik.trans h'.1) n q le_rfl h'.2.1

/-- There is only one next element after i. -/
theorem unique (h : D.IsNext q i u) (h' : D.IsNext q i v) : u = v :=
  le_antisymm (h.le h' le_rfl) (h'.le h le_rfl)

end IsNext

/-- Some extension of a given condition below e₀ decides the next element after i. -/
theorem exists_isNext {q : E} (hq : q ≤ e₀) (i : Idx d) : ∃ r ≤ q, ∃ u, D.IsNext r i u := by
  obtain ⟨r, hr, j, ij, h⟩ := D.high q hq i
  obtain ⟨u, ⟨iu, s, hs, hu⟩, least⟩ :=
    wellFounded_lt.has_min {u : Idx d | i ≤ u ∧ ∃ s ≤ r, D.live s u} ⟨j, ij.le, r, le_rfl, h⟩
  exact ⟨s, hs.trans hr, u, iu, hu, fun k ik ku s' hs' h' ↦ least k ⟨ik, s', hs'.trans hs, h'⟩ ku⟩

/-- Tree-like relations, transferred from D to all ordinals below d: i is below j if the next
element of D after i is below the next one after j, whenever these are decided and different. -/
def onNext (T : TreelikeRelations E J d) : TreelikeRelations E J d where
  edge p x i j := ∀ q ≤ p, q ≤ e₀ → ∀ u v, D.IsNext q i u → D.IsNext q j v → u < v → T.edge q x u v
  mono l h q hq := h q (hq.trans l)
  closed h q hq q₀ u v a b l := T.closed fun r hr ↦ by
    obtain ⟨s, hs, k⟩ := h r (hr.trans hq)
    have sq := hs.trans hr
    exact ⟨s, hs, k s le_rfl (sq.trans q₀) u v (a.mono sq) (b.mono sq) l⟩
  -- Let i < j < k, and let u and v be the next elements after i and j. We decide the next element w
  -- after k. Since v ≤ w, the comparison of u and v follows from those of u and of v with w.
  tree {p x i j k} _ jk a b q hq q₀ u v hu hv uv := T.closed fun r hr ↦ by
    obtain ⟨s, hs, w, hw⟩ := D.exists_isNext (hr.trans q₀) k
    have sq := hs.trans hr
    have vw := (hv.mono sq).le hw jk.le
    have e := a s (sq.trans hq) (sq.trans q₀) u w (hu.mono sq) hw (uv.trans_le vw)
    rcases vw.eq_or_lt with rfl | vw
    · exact ⟨s, hs, e⟩
    exact ⟨s, hs, T.tree uv vw e (b s (sq.trans hq) (sq.trans q₀) v w (hv.mono sq) hw vw)⟩

/-- A finite list s of pairs of ordinals can be replaced by a finite list G of increasing pairs of
elements of D: below some extension of p, every x which satisfies the relations T for the pairs in G
satisfies the transferred relations for the pairs in s. -/
theorem exists_pairs (T : TreelikeRelations E J d) (s : TreelikeRelations.Pairs d) {p : E}
    (hp : p ≤ e₀) : ∃ r ≤ p, ∃ G : TreelikeRelations.Pairs d,
      (∀ z ∈ G, z.1 < z.2 ∧ D.live r z.1 ∧ D.live r z.2) ∧
        ∀ t ≤ r, ∀ x, T.ForcesPairs G t x → (D.onNext T).ForcesPairs s t x := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨p, le_rfl, ∅, by simp, fun _ _ _ _ z hz ↦ (Finset.notMem_empty z hz).elim⟩
  | insert z s _ ih =>
    obtain ⟨r, hr, G, hG, h⟩ := ih
    obtain ⟨r', hr', u, hu⟩ := D.exists_isNext (hr.trans hp) z.1
    obtain ⟨q, hq, v, hv⟩ := D.exists_isNext (hr'.trans (hr.trans hp)) z.2
    have qr := hq.trans hr'
    refine ⟨q, qr.trans hr, if u < v then insert (u, v) G else G, fun y hy ↦ ?_,
      fun t ht x e y hy ↦ ?_⟩
    · have old (h : y ∈ G) : y.1 < y.2 ∧ D.live q y.1 ∧ D.live q y.2 :=
        ⟨(hG y h).1, D.mono qr (hG y h).2.1, D.mono qr (hG y h).2.2⟩
      split at hy
      · rcases Finset.mem_insert.mp hy with rfl | hy
        · exact ⟨‹u < v›, D.mono hq hu.2.1, hv.2.1⟩
        exact old hy
      exact old hy
    rcases Finset.mem_insert.mp hy with rfl | hy
    · rintro q' hq' - a b ha hb ab
      obtain rfl := ha.unique (hu.mono (hq'.trans (ht.trans hq)))
      obtain rfl := hb.unique (hv.mono (hq'.trans ht))
      exact T.mono hq' (e (a, b) (by simp [ab]))
    exact h t (ht.trans qr) x (fun w hw ↦ e w (by split <;> simp [hw])) y hy

end CofinalSet

/-! ### Choices for several groups at the same time

At a singular cardinal there will be too many relations for a single application of coherent
choices. So let them be divided into fewer than d groups; the function `group` says to which group a
relation belongs. Below densely many conditions there are coherent choices for each single group,
and by the mixing lemma we may choose a name for them. Only one thing has to be the same for all
groups, the ordinal at which the choices start. It exists if d remains regular.
-/

/-- Coherent choices, below p, for tree-like relations on the ordinals which belong to a cofinal set
D. The relations are divided into groups. The name `live q a x` says that x belongs to the set which
has been chosen at the ordinal a. -/
structure ChoicesOn {E J I : Type u} [Preorder E] {d : Cardinal.{u}} (T : TreelikeRelations E J d)
    (group : J → I) {e₀ : E} (D : CofinalSet E d e₀) (p : E) where
  start : Idx d
  live : E → Idx d → J → Prop
  keep : ∀ {q r a x}, r ≤ q → live q a x → live r a x
  /-- For every a > start and every group i some extension of any given condition has a finite list
  of increasing pairs of elements of D, such that the set for a contains all x of this group which
  satisfy the relations for these pairs. -/
  large : ∀ q ≤ p, ∀ a, start < a → ∀ i, ∃ r ≤ q, ∃ s : TreelikeRelations.Pairs d,
    (∀ z ∈ s, z.1 < z.2 ∧ D.live r z.1 ∧ D.live r z.2) ∧
      ∀ t ≤ r, ∀ x, group x = i → T.ForcesPairs s t x → ∃ w ≤ t, live w a x
  /-- If a < b belong to D, and if x belongs to the sets for a and for b, then a <_x b. -/
  agree : ∀ {q a b x}, q ≤ p → start < a → a < b → D.live q a → D.live q b → live q a x →
    live q b x → T.edge q x a b

/-- Let E preserve the regularity of d, and let there be coherent choices for fewer than τ relations
on d. Let relations be divided into fewer than d groups, each of which has fewer than τ members.
Then there are coherent choices for all groups on the elements of a given cofinal set D, below some
condition. -/
theorem exists_choicesOn {E J I : Type u} [Preorder E] {τ d : Cardinal.{u}}
    (T : TreelikeRelations E J d) {group : J → I} {e₀ : E} (D : CofinalSet E d e₀) (few : #I < d)
    (small : ∀ i, #{x // group x = i} < τ) (safe : PosetPreservesRegular E d)
    (coh : Iterations.CoherentChoicesAt E τ d) : ∃ e ≤ e₀, Nonempty (ChoicesOn T group D e) := by
  -- For every i we choose a name for a condition in the generic filter together with a coherent
  -- choice below it, for the transferred relations of this group.
  let U (i : I) : TreelikeRelations E {x // group x = i} d := {
    edge := fun p x ↦ (D.onNext T).edge p x
    mono := (D.onNext T).mono
    closed := (D.onNext T).closed
    tree := (D.onNext T).tree }
  choose N hN using fun i ↦ ElementName.choose_below (X := Σ q, (U i).CoherentChoices q) e₀
    (fun e x ↦ e ≤ x.1) (fun q _ ↦ by
      obtain ⟨r, hr, ⟨S⟩⟩ := coh _ (small i) (U i) q
      exact ⟨r, hr, ⟨r, S⟩, le_rfl⟩) fun l h ↦ l.trans h
  -- Below some condition e all these choices start before an ordinal c.
  obtain ⟨M, hM⟩ := exists_name_above safe few fun i ↦ (N i).map fun x ↦ x.2.start
  obtain ⟨e, he, c, hc⟩ := M.dense e₀
  have start {i q x} (hq : q ≤ e) (hx : (N i).read q x) : x.2.start < c :=
    hM i q _ c ⟨x, hx, rfl⟩ (M.mono hq hc)
  refine ⟨e, he, ⟨{
    start := c
    live := fun q a r ↦ ∃ x, (N (group r)).read q x ∧ x.2.live q a ⟨r, rfl⟩
    keep := fun l ⟨x, hx, h⟩ ↦ ⟨x, (N _).mono l hx, x.2.keep l h⟩
    large := fun q hq a ca i ↦ ?_
    agree := ?_ }⟩⟩
  · obtain ⟨q', hq', x, hx⟩ := (N i).dense q
    have qe := hq'.trans hq
    obtain ⟨r, hr, s, _, h⟩ := x.2.large q' (hN i q' (qe.trans he) x hx) a ((start qe hx).trans ca)
    obtain ⟨r', hr', G, hG, k⟩ := D.exists_pairs T s (hr.trans (qe.trans he))
    refine ⟨r', hr'.trans (hr.trans hq'), G, hG, fun t ht y e l ↦ ?_⟩
    obtain ⟨w, hw, l⟩ := h t (ht.trans hr') ⟨y, e⟩ (k t ht y l)
    subst e
    exact ⟨w, hw, x, (N _).mono (hw.trans (ht.trans (hr'.trans hr))) hx, l⟩
  rintro q a b r hq ca ab da db ⟨x, hx, k⟩ ⟨y, hy, l⟩
  obtain rfl := (N _).unique hx hy
  exact x.2.agree (hN _ q (hq.trans he) x hx) ((start hq hx).trans ca) ab k l q le_rfl
    (hq.trans he) a b (.self da) (.self db) ab

/-! ### Lower bounds in a filter

Let names for elements of a filter F_t be given, over W. If the filter is complete, then it contains
an element of C which is below the values of all these names, as far as it is forced what they are.
-/

namespace Centering
variable {B C T W I : Type u} [CompleteBooleanAlgebra B] [CompleteBooleanAlgebra C] [Preorder W]
    {κ : Cardinal.{u}} (F : Centering B C T) (m : CompletionMap W B)

/-- Let the filters be κ-complete, and let fewer than κ names f i for elements of C be given.
Suppose that c forces their values to belong to the filter t. Then there is an element x such that c
forces x to belong to this filter and to be below all the values. -/
theorem exists_lower_bound_of_names [Nonempty I] (short : F.IsComplete κ) (small : #I < κ)
    (f : I → ElementName W C) {t : T} {c : W}
    (val : ∀ i, ∀ w ≤ c, ∀ y, (f i).read w y → m w ≤ F.filterValue t y) :
    ∃ x, m c ≤ F.filterValue t x ∧ ∀ w ≤ c, ∀ i y, (f i).read w y → F.hom (m w) ⊓ x ≤ y := by
  -- We take the meet of the elements of C which are denoted by the names f i.
  refine ⟨⨅ i, ⨆ z : {z : W × C // z.1 ≤ c ∧ (f i).read z.1 z.2}, F.hom (m z.val.1) ⊓ z.val.2, ?_,
    fun w hw i y hy ↦ ?_⟩
  · rw [short I small]
    refine le_iInf fun i ↦ m.le_of_forall_le_exists_le fun r hr ↦ ?_
    obtain ⟨w, hw, y, hy⟩ := (f i).dense r
    refine ⟨w, hw, le_trans ?_ (F.mono t (le_iSup_of_le ⟨(w, y), hw.trans hr, hy⟩ le_rfl))⟩
    rw [F.cut]
    exact le_inf le_rfl (val i w (hw.trans hr) y hy)
  -- The conditions which decide another value than y are incompatible with w.
  refine (inf_le_inf_left _ (iInf_le _ i)).trans ?_
  rw [inf_iSup_eq]
  refine iSup_le ?_
  rintro ⟨⟨w', y'⟩, _, hy'⟩
  by_cases n : m w ⊓ m w' = ⊥
  · rw [← inf_assoc, ← map_inf, n, map_bot, bot_inf_eq]
    exact bot_le
  obtain ⟨v, l, l'⟩ := m.inf_ne_bot_iff.mp n
  rw [(f i).unique ((f i).mono l hy) ((f i).mono l' hy')]
  exact inf_le_right.trans inf_le_right

end Centering

/-! ### Marks

We come to the central argument. Let X be tree-like in C, and let D be the cofinal set of levels
which belong to the branch, in the opinion of a filter t. We have made coherent choices on D for the
relations "the filter r contains X a b", simultaneously for all groups of filters. If r belongs to
the set which has been chosen at a, then we say that r is trusted at a.

Let q be a condition for C and e a condition of E. The pair (q,e) is marked at a if a belongs to D
and every filter which contains the element of q is trusted at a. Let the root of q be below the
projection of e. If the pair is marked at a < b, then every filter which contains the element of q
contains X a b as well, and so q forces X a b. On the other hand, marks occur at arbitrarily large
ordinals: for each group of filters the filter t contains an element y such that all filters of this
group which contain y are trusted at a. We take the meet of a finite list of statements. These
elements are given by E-names. By hypothesis they can be read in V^W, and since the filter t is
complete, it contains a lower bound for all groups.
-/

namespace Centering
variable {B C T W E I : Type u} [CompleteBooleanAlgebra B] [CompleteBooleanAlgebra C] [Preorder W]
    [Preorder E] {d κ : Cardinal.{u}} (F : Centering B C T) (m : CompletionMap W B)
    (π : Projection E W) {X : Idx d → Idx d → C}
    (tree : ∀ {a b c}, a < b → b < c → X a c ⊓ X b c ≤ X a b)

/-- The relations between ordinals below d in the opinion of the filters, as E-names: a is below b
according to the filter r if it contains X a b. -/
def comparisons : TreelikeRelations E T d where
  edge e r a b := F.InFilter m π e r (X a b)
  mono l h := h.mono l
  closed := .of_dense
  tree l h x y := (x.inf y).up (tree l h)

variable {F m π tree} {group : T → I} {e₀ e₁ : E} {D : CofinalSet E d e₀}
    (S : ChoicesOn (F.comparisons m π tree) group D e₁)

/-- Say that the pair of q and e is marked at a if and only if the ordinal a is above the start of
the choices and belongs to D, and e forces that every filter which contains the element of q is
trusted at a. -/
def Marked (q : F.Condition m) (e : E) (a : Idx d) : Prop :=
  S.start < a ∧ D.live e a ∧ ∀ r, ∀ s ≤ e, F.InFilter m π s r q.x → ∃ t ≤ s, S.live t a r

variable {S} {q r : F.Condition m} {e s : E} {a b : Idx d}

/-- Marks are inherited by extensions. -/
theorem Marked.mono (h : Marked S q e a) (hr : r ≤ q) (hs : s ≤ e) : Marked S r s a :=
  ⟨h.1, D.mono hs h.2.1, fun k t ht l ↦ h.2.2 k t (ht.trans hs) (l.up hr.2)⟩

/-- Let e ≤ e₁, and let the root of q be below the projection of e. If the pair of q and e is marked
at a < b, then q forces X a b. For every filter which contains the element of q is trusted at a and
at b, and so it contains X a b. -/
theorem Marked.le_edge (h : Marked S q e a) (k : Marked S q e b) (he : e ≤ e₁)
    (root : q.root ≤ π e) (ab : a < b) : F.conditionMap m q ≤ X a b := by
  refine F.le_of_filterValue_le fun r ↦ (F.cut _ _ _).trans_le ?_
  refine m.le_of_forall_le_imp_le fun w hw ↦ m.le_of_forall_le_exists_le fun v hv ↦ ?_
  -- We extend a given condition v to the projection of an extension s of e.
  have low := (m.monotone hv).trans hw
  obtain ⟨v', h₁, h₂⟩ := m.inf_ne_bot_iff.mp (m.inf_ne_bot_of_le (low.trans inf_le_left))
  obtain ⟨s, hs, sv⟩ := π.lift e v' (h₂.trans root)
  have contains : F.InFilter m π s r q.x :=
    (m.monotone (sv.trans h₁)).trans (low.trans inf_le_right)
  obtain ⟨t, ht, ta⟩ := h.2.2 r s hs contains
  obtain ⟨u, hu, ub⟩ := k.2.2 r t (ht.trans hs) (contains.mono ht)
  have ue := hu.trans (ht.trans hs)
  exact ⟨π u, (π.mono (hu.trans ht)).trans (sv.trans h₁), S.agree (ue.trans he) h.1 ab
    (D.mono ue h.2.1) (D.mono ue k.2.1) (S.keep hu ta) ub⟩

/-- Suppose that the filter t contains X a b whenever a < b belong to D. Let there be fewer than κ
groups of filters, let the filters be κ-complete, and suppose that the quotient E/W adds no new
sequences of length less than κ. Then every e ≤ e₁ has an extension s which belongs to a pair with a
mark at some a > c, where c is any given ordinal. -/
theorem exists_marked (S : ChoicesOn (F.comparisons m π tree) group D e₁) (h₁ : e₁ ≤ e₀)
    (short : F.IsComplete κ) (small : #I < κ) (reads : AddsNoSequences π κ) {t : T}
    (line : ∀ e ≤ e₀, ∀ a b, a < b → D.live e a → D.live e b → F.InFilter m π e t (X a b))
    (he : e ≤ e₁) (c : Idx d) :
    ∃ a > c, ∃ s ≤ e, ∃ q : F.Condition m, q.root = π s ∧ Marked S q s a := by
  obtain ⟨s, hs, a, ha, da⟩ := D.high e (he.trans h₁) (max c S.start)
  obtain ⟨ca, sa⟩ := max_lt_iff.mp ha
  have s₀ := hs.trans (he.trans h₁)
  -- As a is not the last element of D, the filter t is not empty.
  have top {r} (hr : r ≤ s) : F.InFilter m π r t ⊤ := .of_dense fun u hu ↦ by
    obtain ⟨v, hv, b, ab, db⟩ := D.high u (hu.trans (hr.trans s₀)) a
    exact ⟨v, hv, (line v (hv.trans (hu.trans (hr.trans s₀))) a b ab
      (D.mono (hv.trans (hu.trans hr)) da) db).up le_top⟩
  -- Claim. For each group i it is dense below s that some y in the filter t is as required. We take
  -- the meet of a finite list of statements.
  let R (i : I) (r : E) (y : C) := F.InFilter m π r t y ∧
    ∀ k, group k = i → ∀ u ≤ r, F.InFilter m π u k y → ∃ v ≤ u, S.live v a k
  have dense (i) (r) (hr : r ≤ s) : ∃ r' ≤ r, ∃ y, R i r' y := by
    obtain ⟨r', hr', G, hG, big⟩ := S.large r (hr.trans (hs.trans he)) a sa i
    have hr₀ := hr'.trans hr
    exact ⟨r', hr', G.inf fun z ↦ X z.1 z.2, Finset.inf_induction (p := F.InFilter m π r' t)
      (top hr₀) (fun _ hx _ hy ↦ hx.inf hy) fun z hz ↦ line r' (hr₀.trans s₀) z.1 z.2 (hG z hz).1
        (hG z hz).2.1 (hG z hz).2.2, fun k e u hu h ↦ big u hu k e fun z hz ↦
          h.up (Finset.inf_le hz)⟩
  -- We mix these elements to E-names N i, and by hypothesis there is an extension s' of s below
  -- which they can be read as W-names G i.
  choose N hN using fun i ↦ ElementName.choose_below s (R i) (dense i)
    fun l h ↦ ⟨h.1.mono l, fun k e u hu ↦ h.2 k e u (hu.trans l)⟩
  obtain ⟨s', hs', G, same⟩ := reads _ _ small N s
  -- If w is below the projection of some u ≤ s', then some extension of u decides both names for i,
  -- in the same way, and its projection is below w.
  have decide (i) {u} (hu : u ≤ s') {w} (hw : w ≤ π u) :
      ∃ v ≤ u, π v ≤ w ∧ ∃ y, (N i).read v y ∧ (G i).read (π v) y := by
    obtain ⟨w', hw', y, hy⟩ := (G i).dense w
    obtain ⟨v, hv, l⟩ := π.lift u w' (hw'.trans hw)
    obtain ⟨v', hv', y', hy'⟩ := (N i).dense v
    have l' := (π.mono hv').trans l
    obtain rfl := same i v' (hv'.trans (hv.trans hu)) y' y hy' ((G i).mono l' hy)
    exact ⟨v', hv'.trans hv, l'.trans hw', y', hy', (G i).mono l' hy⟩
  have val (i) (w) (hw : w ≤ π s') (y) (hy : (G i).read w y) : m w ≤ F.filterValue t y :=
    m.le_of_forall_le_exists_le fun w' hw' ↦ by
      obtain ⟨v, hv, l, y', h, h'⟩ := decide i le_rfl (hw'.trans hw)
      obtain rfl := (G i).unique h' ((G i).mono (l.trans hw') hy)
      exact ⟨π v, l, (hN i v (hv.trans hs') y' h).1⟩
  -- The filter t contains a lower bound x of all these elements. This gives the pair.
  have _ : Nonempty I := ⟨group t⟩
  obtain ⟨x, hx, low⟩ := F.exists_lower_bound_of_names m short small G val
  refine ⟨a, ca, s', hs'.trans hs, ⟨π s', x, t, hx⟩, rfl, sa, D.mono hs' da, fun k u hu h ↦ ?_⟩
  obtain ⟨v, hv, -, y, hy, hy'⟩ := decide (group k) hu le_rfl
  have contains : F.InFilter m π v k (F.hom (m (π v)) ⊓ x) := by
    rw [InFilter, F.cut]
    exact le_inf le_rfl (h.mono hv)
  obtain ⟨u', hu', l⟩ := (hN _ v (hv.trans (hu.trans hs')) y hy).2 k rfl v le_rfl
    (contains.up (low _ (π.mono (hv.trans hu)) _ y hy'))
  exact ⟨u', hu'.trans hv, l⟩

end Centering

/-! ### Marks which occur cofinally often

So far we have marks at arbitrarily large ordinals, but possibly with a different pair each time. Is
there a single pair below which marks at arbitrarily large ordinals occur densely often? Let us say
that a pair is stopped at c if none of its extensions has a mark above c. Suppose that there are
fewer than d filters, and that d remains regular. Then there is an ordinal c such that the following
is forced: if some condition with a given filter is stopped at all, then some condition with this
filter is stopped before c. Now we take a pair with a mark above c. If it had a stopped extension,
then this extension would be compatible with a condition of the same filter which is stopped before
c. But a common extension inherits the mark.
-/

/-- Let marks on pairs of conditions be inherited by extensions, and suppose that below every e ≤ e₁
there are pairs with marks at arbitrarily large ordinals. Let there be fewer than d filters, and let
E preserve the regularity of d. Then below some pair marks at arbitrarily large ordinals are dense.
-/
theorem Centering.exists_cofinal_marks {B C T W E : Type u} [CompleteBooleanAlgebra B]
    [CompleteBooleanAlgebra C] [Preorder W] [Preorder E] {d : Cardinal.{u}} (F : Centering B C T)
    (m : CompletionMap W B) (π : Projection E W) (safe : PosetPreservesRegular E d) (size : #T < d)
    {mark : F.Condition m → E → Idx d → Prop}
    (keep : ∀ {q r e s a}, r ≤ q → s ≤ e → mark q e a → mark r s a) (e₁ : E)
    (high : ∀ e ≤ e₁, ∀ c, ∃ a > c, ∃ s ≤ e, ∃ q : F.Condition m, q.root = π s ∧ mark q s a) :
    ∃ e ≤ e₁, ∃ q : F.Condition m, q.root = π e ∧ ∀ r ≤ q, ∀ s ≤ e, r.root ≤ π s →
      ∀ c, ∃ a > c, ∃ r' ≤ r, ∃ s' ≤ s, r'.root ≤ π s' ∧ mark r' s' a := by
  let Stops (q : F.Condition m) (e : E) (c : Idx d) :=
    ∀ r ≤ q, ∀ s ≤ e, r.root ≤ π s → ∀ a > c, ¬mark r s a
  obtain ⟨e, he, c, copy⟩ := early (toCompletion E) safe size e₁ fun s t c ↦
    ∃ q : F.Condition m, q.tag = t ∧ π s ≤ q.root ∧ Stops q s c
  obtain ⟨a, ca, s, hs, q, eq, h⟩ := high e he c
  refine ⟨s, hs.trans he, q, eq, fun q₁ hq₁ s₁ hs₁ l c₁ ↦ ?_⟩
  by_contra! stop
  -- Suppose that (q₁,s₁) is stopped at c₁. We extend s₁ to a condition whose projection is below
  -- the root of q₁. Then there is q₂ with the same filter which is stopped at some c' < c.
  obtain ⟨s₂, hs₂, l₂⟩ := π.lift s₁ q₁.root l
  obtain ⟨s₃, hs₃, s', l', c', cc, q₂, tag, l₃, stop'⟩ := copy s₂ (hs₂.trans (hs₁.trans hs)) q₁.tag
    c₁ ⟨q₁, rfl, l₂, fun r hr u hu l a ha ↦ stop a ha r hr u (hu.trans hs₂) l⟩
  obtain ⟨q₃, h₁, h₂, eq₃, _⟩ := (F.centeredByFilter m).meet (p := q₁) (q := q₂) tag.symm (π s₃)
    ((π.mono hs₃).trans l₂) ((π.mono l').trans l₃)
  exact stop' q₃ h₂ s₃ l' eq₃.le a (cc.trans ca)
    (keep (h₁.trans hq₁) (hs₃.trans (hs₂.trans hs₁)) h)

/-! ### From the opinion of a filter to a branch

Now let S be a tree in V^C, and suppose that in V^E it has a cofinal branch with a constant label v,
in the opinion of one filter t. We put a node x on a new branch if x is below some marked node
(a,v). Since marks occur cofinally often, and since any two marked nodes are related, this gives a
cofinal branch in the extension by C and E together. The conditions for this extension are the pairs
of a condition p for C and a condition e of E such that the root of p is below the projection of e.
They form the amalgamated product of C and E over B.
-/

/-- A name, over the amalgamated product of P and E over W and below (u,b), for a cofinal branch
through the tree T in V^P. It contains a node on every level, and no two of its nodes are forced to
be incompatible. -/
structure Posets.AmalgamatedBranch {W P E V : Type u} [Preorder W] [Preorder P] [Preorder E]
    {d : Cardinal.{u}} (ρ : Projection P W) (π : Projection E W) (T : IncompatibleNodes P d V)
    (u : P) (b : E) where
  /-- The pair (p,s) forces that the node x is on the branch. -/
  read : P → E → TreeNode d V → Prop
  mono : ∀ {p q r s x}, q ≤ p → s ≤ r → read p r x → read q s x
  dense : ∀ p ≤ u, ∀ s ≤ b, ρ p ≤ π s → ∀ i, ∃ q ≤ p, ∃ r ≤ s, ρ q ≤ π r ∧ ∃ v, read q r (i, v)
  ok : ∀ {p s x y}, p ≤ u → s ≤ b → ρ p ≤ π s → read p s x → read p s y → ¬ T.bad p x y

namespace Centering
variable {B C T W E I : Type u} [CompleteBooleanAlgebra B] [CompleteBooleanAlgebra C] [Preorder W]
    [Preorder E] {τ d κ : Cardinal.{u}} (F : Centering B C T) (m : CompletionMap W B)
    (π : Projection E W)

/-- Let B be the completion of W, let E project to W, and let C be centered over B by fewer than d
filters, which are divided into fewer than κ and fewer than d groups with fewer than τ members each.
Suppose that the filters are κ-complete, that E preserves the regularity of d and has coherent
choices for fewer than τ relations on d, and that E/W adds no new sequences of length less than κ.
Let S be a tree of height d in V^C, and suppose that in V^E it has a cofinal branch with a constant
label, in the opinion of one filter. Then S has a cofinal branch in the extension by the amalgamated
product of C and E over B, below some pair (u,b). -/
theorem exists_amalgamatedBranch (short : F.IsComplete κ) {group : T → I} (small : #I < κ)
    (few : #I < d) (members : ∀ i, #{t // group t = i} < τ) (size : #T < d)
    (safe : PosetPreservesRegular E d) (coh : Iterations.CoherentChoicesAt E τ d)
    (reads : AddsNoSequences π κ) {p : C} (S : BooleanTree C τ d p) {e : E} {l : T × Idx τ}
    (L : (F.opinions m π S).Line e l) :
    ∃ (u : F.Condition m) (b : E), π b ≤ u.root ∧ Nonempty (AmalgamatedBranch (F.conditionRoot m) π
      (S.incompatibleNodes (F.conditionMap m)) u b) := by
  obtain ⟨t, v⟩ := l
  let val := F.conditionMap m
  let X (a b : Idx d) := S.edge (a, v) (b, v)
  have tree {a b c} (ab : a < b) (_ : b < c) : X a c ⊓ X b c ≤ X a b := S.compare _ _ (c, v) ab
  have line (s) (hs : s ≤ e) (a b) (ab : a < b) (ha : L.live s a) (hb : L.live s b) :
      F.InFilter m π s t (X a b) := .of_dense fun r hr ↦ by
    obtain ⟨r', hr', h⟩ := L.edge (hr.trans hs) ab (L.mono hr ha) (L.mono hr hb)
    exact ⟨r', hr', h.2⟩
  -- We make coherent choices on the levels of the branch, and we find a pair (u,b) below which
  -- marks occur cofinally often.
  obtain ⟨e₁, h₁, ⟨K⟩⟩ :=
    exists_choicesOn (F.comparisons m π tree) L.toCofinalSet few members safe coh
  obtain ⟨b, hb, u, eq, high⟩ := F.exists_cofinal_marks m π safe size (mark := Marked K)
    (fun l l' h ↦ h.mono l l') e₁ fun s hs c ↦ exists_marked K h₁ short small reads line hs c
  refine ⟨u, b, eq.ge, ⟨{
    read := fun q s x ↦ ∃ a, Marked K q s a ∧ val q ≤ S.edge x (a, v)
    mono := fun l l' ⟨a, h, k⟩ ↦ ⟨a, h.mono l l', (val.monotone l).trans k⟩
    dense := fun q hq s hs l i ↦ ?_
    ok := fun {q s x y} hq hs l ⟨a, h, k⟩ ⟨a', h', k'⟩ bad ↦ ?_ }⟩⟩
  -- There are nodes on every level i. We extend (q,s) to a pair with a mark a above i, and then to
  -- one with a further mark c above a. It forces (a,v) to be a node of the tree, since this node is
  -- below (c,v), and so (a,v) has a predecessor on the level i.
  · obtain ⟨a, ia, q₁, hq₁, s₁, hs₁, l₁, m₁⟩ := high q hq s hs l i
    obtain ⟨c, ac, q₂, hq₂, s₂, hs₂, l₂, m₂⟩ := high q₁ (hq₁.trans hq) s₁ (hs₁.trans hs) l₁ a
    have edge := (m₁.mono hq₂ hs₂).le_edge m₂ ((hs₂.trans (hs₁.trans hs)).trans hb) l₂ ac
    obtain ⟨q₃, hq₃, w, k⟩ :=
      exists_le_component val _ ((edge.trans (S.source _ _)).trans (S.pred i (a, v) ia))
    exact ⟨q₃, hq₃.trans (hq₂.trans hq₁), s₂, hs₂.trans hs₁, hq₃.1.trans l₂, w, a,
      m₁.mono (hq₃.trans hq₂) hs₂, k⟩
  -- Two nodes on the branch are compatible. Suppose that they are below (a,v) and below (a',v). We
  -- find an extension with a mark c above a and a'. Then both nodes are below (c,v).
  obtain ⟨c, hc, q₁, hq₁, s₁, hs₁, l₁, m₁⟩ := high q hq s hs l (max a a')
  obtain ⟨ac, ac'⟩ := max_lt_iff.mp hc
  have sb := (hs₁.trans hs).trans hb
  refine val.not_le_compl_of_le (le_trans ?_ (le_iSup _ (c, v))) ((val.monotone hq₁).trans bad)
  exact le_inf
    ((le_inf ((val.monotone hq₁).trans k) ((h.mono hq₁ hs₁).le_edge m₁ sb l₁ ac)).trans
      (S.trans _ _ _))
    ((le_inf ((val.monotone hq₁).trans k') ((h'.mono hq₁ hs₁).le_edge m₁ sb l₁ ac')).trans
      (S.trans _ _ _))

end Centering

/-! ### Good pairs, and the theorem on centered extensions

We define good pairs, as explained in the introduction, and we prove that they are what we need. If
E is a partial ordering W with completion B, then the amalgamated product adds nothing to C. In this
case we need only one group, which contains all filters, and every filter is closed under finite
meets. So the two principles for V^B give cofinal branches in V^C.
-/

namespace Centering
variable {B C T : Type u} [CompleteBooleanAlgebra B] [CompleteBooleanAlgebra C] {τ d : Cardinal.{u}}

/-- Say that (τ,d) is a good pair in V^B if and only if τ < d, the cardinal d is regular, and B has
the following three properties. Note that nothing is said about τ, which may itself be collapsed. -/
structure IsGoodPair (B : Type u) [CompleteBooleanAlgebra B] (τ d : Cardinal.{u}) : Prop where
  lt : τ < d
  regular : d.IsRegular
  /-- B preserves the regularity of d. -/
  safe : PreservesRegular B d
  /-- Every set of size less than d is an image of τ, with Boolean value 1. -/
  collapse : ∀ X : Type u, #X < d → ontoVal B (Idx τ) X = ⊤
  /-- Some partial ordering with completion B has the tree property for systems and coherent choices
  at (τ,d). -/
  principles : ∃ (P : Type u) (_ : Preorder P) (_ : CompletionMap P B),
    TreePropertyForSystems P τ d ∧ Iterations.CoherentChoicesAt P τ d

/-- The theorem on centered extensions. Let τ be infinite, and let (τ,d) be a good pair in V^B. If C
is centered over B by fewer than τ filters, then in V^C every tree of height d with levels of size
at most τ has a cofinal branch. -/
theorem treesVal_eq_top (F : Centering B C T) (inf : ℵ₀ ≤ τ) (small : #T < τ)
    (h : IsGoodPair B τ d) : treesVal C (Idx d) (Idx τ) = ⊤ := by
  obtain ⟨high, reg, safe, -, W, _, m, systems, coh⟩ := h
  have safe : PosetPreservesRegular W d :=
    PreservesRegular.of_completionMap safe m (toCompletion W)
  have one : #PUnit.{u+1} < ℵ₀ := mk_punit.le.trans_lt one_lt_aleph0
  refine TreeProperty.treesVal_eq_top (F.conditionMap m) reg.aleph0_le fun p np S ↦ ?_
  -- The tree has a cofinal branch in the opinion of one filter, and so it has one in the extension
  -- by the amalgamated product of C and W.
  obtain ⟨_, _, ⟨L⟩⟩ := F.exists_line_in_filter m S inf small high safe systems np
  obtain ⟨u, b, bu, ⟨A⟩⟩ := F.exists_amalgamatedBranch m (.refl W) F.short_aleph0
    (group := fun _ ↦ PUnit.unit.{u+1}) one (one.trans_le reg.aleph0_le)
    (fun _ ↦ (mk_subtype_le _).trans_lt small) (small.trans high) safe coh
    (fun _ _ _ f s ↦ ⟨s, le_rfl, f, fun i _ _ _ _ ↦ (f i).unique⟩) S L
  -- The second member of a pair can be replaced by the root of the first one. So this is a branch
  -- in V^C, below the condition u' which we obtain from u if we extend its root to b.
  obtain ⟨u', hu, eq, _⟩ := (F.centeredByFilter m).shift u b bu
  exact ⟨u', ⟨{
    read := fun q x ↦ A.read q q.root x
    mono := fun l h ↦ A.mono l l.1 h
    dense := fun q hq i ↦ by
      obtain ⟨r, hr, s, _, l, v, h⟩ := A.dense q (hq.trans hu) q.root (hq.1.trans eq.le) le_rfl i
      exact ⟨r, hr, v, A.mono le_rfl l h⟩
    ok := fun hq h k ↦ A.ok (hq.trans hu) (hq.1.trans eq.le) le_rfl h k }⟩⟩

end Centering

end TreeProperty
