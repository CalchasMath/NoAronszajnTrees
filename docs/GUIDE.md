# The tree property at every regular cardinal above $\omega_1$

## 1. The theorem

**Theorem.** *Assume there is a Vopěnka cardinal $T$. There is a countable
transitive model of ZFC in which every regular cardinal above $\omega_1$ has
the tree property.*

A $\kappa$-tree has height $\kappa$ and nonempty levels of size less than
$\kappa$. The predecessors of each node are well ordered by the tree order.
A cofinal branch meets every level. The **tree property** at $\kappa$ says
that every $\kappa$-tree has a cofinal branch.

All the cardinals in the conclusion are computed in the same model. Even at
the bottom of the interval this convention matters. The initial condition
constructed in §8 makes the ground model's $\omega_1$ countable.

Two restrictions on the construction are worth keeping in mind. First, by
Specker's theorem, if $\mu$ is infinite and $2^\mu=\mu^+$, there is a
$\mu^{++}$-Aronszajn tree. In the desired model we must have $2^\mu>\mu^+$
at every infinite $\mu$, including the singular strong limits. We use this
observation only for motivation.

Second, we propose to take the sets of rank less than $T$ in a forcing
extension. How do we keep $T$ regular while arranging the tree property
below it? In the [terminal forcing](#3-the-terminal-forcing) a condition
is itself a small complete Boolean algebra. One such algebra suffices to
decide any prescribed family of fewer than $T$ dense sets, in the sense of
§3. [Sections 4–7](#4-the-successor-of-a-regular-cardinal) construct the
algebras used in that argument.

We freely speak of generic extensions. The Lean proofs use names, Boolean
values and density. The [dictionary](#9-dictionary) gives the corresponding
definitions and lemmas.

### Two consequences of the hypothesis

Fix an inaccessible $T$ satisfying the following principle. Given a language of cardinality
less than $T$ and a sequence $\langle\mathcal A_i:i<T\rangle$ of structures for this language,
each of cardinality less than $T$, there are distinct $i,j$ and an elementary embedding of
$\mathcal A_i$ into $\mathcal A_j$.

**Fact 1.1.** *There are arbitrarily large inaccessible $d<T$ such that for every $I$ of
cardinality less than $T$ there is a normal fine $d$-complete ultrafilter on
$\mathcal P_d(I)$.*

Here $\mathcal P_d(I)=[I]^{<d}$. At each of the cardinals we choose, a Menas
function bounds the sizes of the forcings offered in the lottery of §7.

For the second consequence fix a set of eligible cardinals below $T$ containing all sufficiently
large inaccessible closure points of a given function. At each eligible $t$ prescribe sets $X_i(t)$
of size less than $T$, with fewer than $T$ indices. Form types from these sets and the ordinals
below $t$ by taking power sets and function spaces. Prescribe fewer than $T$ constants in these
types, in the same signature at each $t$. Operations on an algebra, for example, can be constants.

**Fact 1.2.** *Given $b<T$ and a function $f$ on the cardinals below $T$ with values below $T$,
one can find eligible $t,r$ with*

$$
 b<t<r<T,\qquad f(t)<r,
$$

*where $t$ is inaccessible, and maps $j$ from the types at $t$ to the corresponding types at
$r$ preserving the specified constants, membership and evaluation. The maps fix the ordinals
below $t$.*

Include $f$ among the functions under which $r$ is closed. We are free to
choose the data at $t$ separately for each $t$. In §3 we choose them after
the dense sets have been given. No elementarity hypothesis on the dense
sets is involved. Whenever the argument requires $j$ to respect a particular
operation, we include it among the constants.

## 2. The Boolean formulation

Let $C$ be a complete Boolean algebra. If $d$ is a regular cardinal of the ground model,
say that $C$ is **good at $d$** if the disjunction of the following three statements has
Boolean value one.

1. Every ordinal less than $d$ is countable.
2. For some ground model cardinal $a<d$ there is a partial map from $a$ cofinal in $d$.
3. For some ground model cardinal $a<d$ each ordinal less than $d$ is the range of a
   partial map on $a$, and every tree of height $d$ with levels of cardinality at most $a$
   has a cofinal branch.

Both the alternative and the witness $a$ may depend on the condition.
We say that $C$ is good **through** $\lambda$ if it is good at every ground
model regular cardinal $d\leq\lambda$. For a forcing we apply this terminology
to its completion.

It suffices to consider ground model regular cardinals. A map witnessing
that an ordinal is singular or is not a cardinal remains a witness in the
extension. If $d$ is still regular and exceeds $\omega_1$ there, only (3)
can hold. Every level of a $d$-tree then has size at most $|a|$, so (3)
gives a cofinal branch.

An extension of $C$ is given by a complete homomorphism $h:C\longrightarrow C'$. We allow
a kernel. In particular, $x\mapsto x\wedge p$ gives the relative algebra $C\mathbin{\upharpoonright}p$.
We say that the extension adds no subsets of $a$ if for each sequence of $a$ elements of $C'$,
densely below one the sequence agrees with the image under $h$ of a sequence from $C$.
Agreement below $q$ means agreement after meeting each term with $q$.

**Lemma 2.1.** *Suppose that $a$ is infinite, $C$ is good through $a$, and the extension
$C'$ adds no subsets of $a$. Then $C'$ is good through $a$.*

**Proof.** Code the functions, orders and branches in the definition by
matrices of at most $a$ Boolean values. Densely in $C'$ these matrices are
images of matrices over $C$. Apply goodness in $C$ and carry the witnesses
forward. $\square$

We also use this argument at inverse limits. A surjective Boolean homomorphism
preserving joins of length less than an uncountable $\lambda$ carries the
Boolean value of goodness at $d<\lambda$ to the corresponding value in its
range.

**Theorem 2.2.** *Let $C$ be a nontrivial complete Boolean algebra. Suppose that*

1. *in the Boolean extension each ground model set of size less than $T$ has fewer than $T$ subsets,*
2. *$C$ is good at every regular $d<T$, and*
3. *$C$ preserves the regularity of $T$.*

*Then there is a model as in the theorem of §1.*

Conditions (1) and (3) give the rank bounds for the power set and replacement
axioms. In particular, the values of a function on a set of size less than $T$
have ranks bounded below $T$ if each value has rank less than $T$. Condition
(2) gives the tree property.

**Small names.** Call a name $x$ small if each of its immediate subnames is
small and

$$
 \bigvee_{\operatorname{rank}(y)<T}\Vert x=y\Vert=1.
$$

The distinction between Boolean and external rank is important. Small names
are closed under mixing along maximal antichains. Names of external rank
less than $T$ need not be. For example, on an antichain
$\langle b_\alpha:\alpha<T\rangle$ mix the names $\check\alpha$.
An ultrafilter containing $\bigvee_{\alpha<T}b_\alpha$ and omitting every
bounded initial join interprets the mixture as an ordinal above every
$\check\alpha$ for $\alpha<T$.

For an ultrafilter $U$ on $C$, identify small names $x,y$ if
$\Vert x=y\Vert\in U$ and interpret membership in the same way. The example
shows why a class in this quotient need not have a representative of external
rank less than $T$.

We use the following elementary observation repeatedly. Suppose a property
of ultrafilters has Boolean value $b$, and that for each $i$ the property
holds for every ultrafilter containing $b_i$. Then $b_i\leq b$ for each $i$,
whence $\bigvee_i b_i\leq b$. This argument does not require an ultrafilter
containing the join to contain a summand.

Mixing gives a witness attaining the Boolean value of an existential
formula. Induction on formulas now gives Boolean values for all first-order
formulas with small names as parameters, so the observation applies to
both axiom schemes. For Replacement, local bounds on the ranks of the
possible values give a set containing the range. Uniqueness and Separation
give the range itself.

**Well-foundedness.** The full quotient may be ill-founded. We choose $U$
so that a countable elementary substructure of the quotient is well founded.
Before choosing $U$, use mixing to assign a name to each closed Skolem term.
In any quotient, each existential formula with parameters among the
classes of these names has a witness among them whenever it holds.

Enumerate the terms. When we come to the name $x$, let $b$ be the current
nonzero condition. Among the small names $x^*$ for which
$q_x=b\wedge\Vert x=x^*\Vert>0$, choose one of least external rank. There
is at least one choice, namely $x$. Continue below $q_x$. Let $U$ contain
the resulting descending sequence.

Suppose $[x]\in[y]$ in the quotient. Since $[y]=[y^*]$, we have
$q_x\wedge\Vert x\in y^*\Vert>0$. Expanding the Boolean value of membership,
we find an immediate subname $z$ of $y^*$ with
$q_x\wedge\Vert x=z\Vert>0$. By minimality,

$$
 \operatorname{rank}(x^*)\leq\operatorname{rank}(z)<\operatorname{rank}(y^*).
$$

Choose one term for each class in the elementary substructure. The corresponding
ranks decrease along membership, proving well-foundedness in the ground universe.
The Mostowski collapse gives the countable transitive model.

## 3. The terminal forcing

### Conditions

Let $\langle B_i:i\in I\rangle$ be a system of complete Boolean algebras with distinct
regular uncountable lengths $a_i<T$ and coherent maps from shorter to longer bases.
The bases will be the completions of initial segments of an iteration. We first describe
the forcing $\mathbb P$ obtained from them.

Write a condition as $p=(E,a)$, suppressing the map from the base $B_i$ of length $a$ and
the labels on $E$. We require the following.

* $E$ is nontrivial, complete and of cardinality less than $T$. It preserves the regularity
  of $a$ and is good through $a$.
* Over $B_i$ the algebra $E$ is centered by fewer than $a$ filters, and the quotient has
  a dense subset of cardinality at most $a$.

The second clause has a useful algebraic form. A dense set for the quotient is a set $S$
such that the nonzero elements of the form $h(b)\wedge s$, for $b\in B_i$ and $s\in S$,
are dense in $E$. Centering is expressed by $B_i$-values for membership in filters which
cover the positive part of the quotient.

For $(E',a')\leq(E,a)$ we require $a'\geq a$ and a complete homomorphism
$E\to E'$ which commutes with the base maps and adds no subsets of $a$.
Each condition uses fewer than $T$ ordinals below $T$ as labels. Every
element of $E$ has a label. An extension retains each old label and interprets
it as the image of the element it labelled. This determines the homomorphism
uniquely. Restriction to any nonzero element of $E$ is an extension of the
same length.

### Deciding dense sets

For a set $D$ of conditions say that $q=(E,a)$ **decides** $D$ if for every $x\in E^+$
there are $0<y\leq x$ and $p\in D$ such that the relative algebra
$E\mathbin{\upharpoonright}y$, with the induced data, extends $p$.

**Theorem 3.1.** *For the bases constructed below, suppose that $p\in\mathbb P$, $b<T$ and
$\langle D_x:x\in X\rangle$ is a family of dense sets with $|X|<T$. There is a $q\leq p$
of length at least $b$ which decides every $D_x$.*

The restrictions witnessing the decision may vary with $x$. We do not
require $q$ to belong to every $D_x$, even when the $D_x$ are open.

**Theorem 3.2.** *The regular completion of $\mathbb P$ satisfies the three requirements of
Theorem 2.2.*

**Proof.** Let $\dot f$ name a function from $X$ to $T$, where $|X|<T$.
Apply Theorem 3.1 to the dense sets deciding $\dot f(x)$ for $x\in X$.
Write $q=(E,a)$ for the resulting condition. For each $x$ and $u\in E^+$
choose a restriction below $u$ deciding $\dot f(x)$. There are at most
$|X|\cdot|E|<T$ values so chosen.

Why do these values suffice? Given $r\leq q$, let $u$ be the least element
of $E$ whose image in the algebra of $r$ is $1$. Every nonzero $y\leq u$
has nonzero image. For each $x$ we can therefore restrict $r$ to the image
of the chosen $y$ below $u$. This forces the chosen value of $\dot f(x)$.
By regularity in the ground model, $q$ forces the range to be bounded in $T$.

Now fix a condition of length $a\geq|X|$ and consider a name for a subset of $X$. The same
argument applied to membership gives, densely, a name over the algebra of a stronger condition.
The stronger algebra adds no subsets of $a$ over the given one. Consequently the original
algebra already supplies names for all the subsets of $X$ below that condition. There are fewer
than $T$ such names, by the strong limit property. Finally, conditions of length at least $d$
are dense for every $d<T$. Lemma 2.1 at these conditions proves the remaining assertion. $\square$

### Proof of Theorem 3.1

It suffices to treat a nonempty family of size less than the length
$\delta$ of $p$. Indeed, first apply this case to $\{\mathbb P\}$ to
increase the length beyond both $b$ and the size of the given family.
Unless the family is empty, apply it again at the new length.

List the dense sets as $\langle D_\alpha:\alpha<\delta\rangle$, repeating
each cofinally often. We shall choose an eligible $t>b$ above the data
of $p$ and use a base $B(t)$ of length $\xi>t$.

Over this one base form an inverse system

$$
 X_0\longleftarrow X_1\longleftarrow \cdots
 \longleftarrow X_\alpha\longleftarrow X_{\alpha+1}\longleftarrow\cdots
 \qquad(\alpha<\delta).
$$

Take $X_0$ extending $p$. At stage $\alpha+1$ decide $D_\alpha$ by
restriction. The backward homomorphism fixes the base and preserves joins
of fewer than $t$ terms in the ground model. It acts as an $X_\alpha$-valued
measure, with a normality condition relative to a set $H_\alpha$ of size
greater than $t$. At limits take the algebra of coherent threads. Restrict
the final limit to a nonzero part extending $p$. By cofinal repetition,
restrictions deciding any given $D_\alpha$ are dense there.

**The successor step.** Fix $\alpha$ and put $X=X_\alpha$. We must obtain a map into $X$
from an algebra which decides $D_\alpha$. First construct a product $Y(t,\alpha)$ which
does not depend on the choice of $X$.

Call an extension $A$ of the base **absorbing** from $a$ to $\xi$ if every extension of
$A$ which is centered by fewer than $a$ filters, has quotient density at most $a$ and is
good through $a$, is good through $\xi$. For a candidate $y=(E_y,a_y)$ from $D_\alpha$
with data below $t$, use an absorbing algebra $A$ from $a_y$ to $\xi$. Both arrows in
$B_y\to B(t)\to A$, where $B_y$ is the base of $y$, are injective and
add no subsets of $a_y$. The quotient of $A$ over $B(t)$ has a dense
subset of size at most $|H_\alpha|$. Injectivity keeps the support of $y$
nonzero in the amalgam of $E_y$ and $A$ over $B_y$. The amalgam adds no
subsets of $a_y$ over $E_y$ and is small over $A$ in the sense above.
Lemma 2.1 and absorption give goodness through $\xi$.
Candidates also satisfy $a_y\geq\delta$ and preserve the regularity of $\delta$.

Take the Boolean product of the amalgams for all the candidates. Factors are repeated with
a small subset of $H_\alpha$ and auxiliary data specifying a table. In the product a dense set
of restrictions chooses a factor and hence a member of $D_\alpha$.

**The order of the choices.** For each possible $t$ make all the products $Y(t,\alpha)$.
Consider the algebras $X$ allowed at a stage over $B(t)$. Given a positive $x\in X$, a
labelled copy of $X\mathbin{\upharpoonright}x$ is itself a condition of length $\xi$. By
density some $y\in D_\alpha$ extends it. The size and labelling bounds leave fewer than $T$
cases to consider at $t$. Regularity gives a single bound $f(t)<T$ on the data required for
these choices, for all $\alpha<\delta$.

Apply Fact 1.2 **after** the products and the bounds have been chosen. Include the operations
and tables among the prescribed constants. We obtain $t<r$ with $f(t)<r$ and maps taking
the product data at $t$ to the product data at $r$. In particular, the extension $y$ chosen
above is available as a candidate on the $r$ side. This is the only point at which we must
accommodate arbitrary dense subsets of the terminal forcing.

In the larger product use the factor given by this $y$, the set $j\mathbin{''}H_\alpha$ and
the corresponding table. Evaluation at the factor maps $Y(t,\alpha)$ into a common
algebra with $X$. Once the two maps from the base agree on a nonzero part, we use the
fact that the extension adds no subsets of the prescribed length. On a nonzero piece one can read the images of elements of $Y(t,\alpha)$
as elements of $X$. Their values are unique on the projection of this piece to $X$.
Such projections are dense, so the local definitions combine along a maximal antichain
of $X$. No common extension of the different choices of $y$ is needed.

For surjectivity, centering gives each $x\in X$ a code in $B(t)^{H_\alpha}$. Use a table
containing these codes together with the images of the corresponding elements of $X$.
The element of the smaller product answering the code of $x$ then maps to $x$.

**The master condition.** There are two maps from $B(t)$ to $B(r)$, the map just obtained
and the map of the system of bases. We need agreement on a nonzero part of the support
of the chosen candidate. Present the base at $t$ as the completion of
$R(t)*\dot Q(t)$, where bounded subsets of $t$ code the conditions of $R(t)$. The root codes are coherent under restriction, so that transport by $j$ agrees on
the earlier root with the specified projection. The first factor at $r$ projects onto
the entire iteration at $t$, inducing the given base map. It therefore supplies a filter
on that iteration. The images of its second coordinates form
a directed family of size less than $r$ in $\dot Q(r)$. Directed closure gives one common
extension $g$. The join of all $(u,g)$, for $u\in R(r)$, meets every positive root
support. The two maps agree below this join, so the same choice works for every
candidate. No lifting through $X$ is required.

**Limits.** For a limit segment put $\nu=\sup_\alpha |H_\alpha|$, taking the supremum over
that segment. Below $t$, the completeness of the backward maps transfers goodness. The step conditions
give a cofinal map from the index set into $t$ and a partial surjection from $t$ onto $\nu$.
For the latter, lift each row of a trace matrix. At a successor cut the preimages down by
the trace and remove overlaps. The diagonal union identity keeps their images unchanged.
At a limit all the pairwise meets are zero at every coordinate, which suffices.
The limit is centered over the base by at most $\nu$ filters. It remains
to treat $\nu^+$ and the higher cardinals in centered extensions of the
base. Sections 4–7 also supply the absorbing extensions and the factorization
used for the master condition. See [the hypotheses on the bases](../NoAronszajn/TerminalForcing/PlacesForRuns.lean).

## 4. The successor of a regular cardinal

Fix regular cardinals $\beta<\tau<\xi$, with $\xi$ as in Fact 1.1. Let $P$ have cardinality
less than $\xi$. In the notation $M(\beta,\tau,\xi)$ the dependence on $P$ is suppressed.
A condition has two coordinates.

* The first is a partial function on $\xi$ of size less than $\beta$ whose values are names
  for elements of $2$. This is the Cohen part.
* For $\alpha<\xi$ the second coordinate gives approximations to a map from $\tau$ onto
  $\alpha$, using names over $P$ and the Cohen part below $\alpha$. Fewer than $\tau$ values
  are specified altogether. A dummy value permits the empty range.

In applications the Cohen names may be taken over a projection of $P$. Both coordinates have
two orderings. In one, equality of an old value with a new value is forced. In the other,
the old name itself is retained. If an extension in the first ordering is given, replace
the values on the old domain by the old names. This gives an equivalent extension in the
second ordering below the condition forcing agreement. This gives a projection from
the product with literal extension onto the iteration. Under literal extension
the Cohen and collapse coordinates are $<\beta$-closed and $<\tau$-closed,
respectively, by unions. The product is $\xi$-Knaster by a $\Delta$-system argument.

Two provisos are important.

* The size bound on $P$ alone does not suffice for the tree property. For instance the
  forcing of finite sequences in $\tau$ has size $\tau$ and makes $\tau$ countable.
  Collapsing the intervening cardinals while preserving $\xi$ would then give
  $\xi=\omega_1$. The proof uses the factorization hypotheses called
  [`Levels`](../NoAronszajn/PreparedCardinals/FewAnswers.lean#L157) and
  [`BaseAt`](../NoAronszajn/PreparedCardinals/LiftedEmbedding.lean#L399).
  Among other things they imply that the earlier forcing preserves the regularity of $\tau$.
* Literal closure and a uniform lower bound for a family of requests depending on a generic
  filter are different assertions. At the collapse coordinate for $\alpha$, a name sees only
  the earlier Cohen bits. The bit at $\alpha$ can request one of two incompatible values at
  that coordinate. A single name using only the earlier bits cannot satisfy both requests in
  their respective cases. The proof uses lower bounds relative to the part of the forcing
  visible to the names.

For an embedding with critical point $\xi$, the image of the forcing has additional Cohen
coordinates and additional collapse coordinates indexed in $[\xi,j(\xi))$. Over the old Cohen
part the residual collapse is directed closed for families of size less than $\tau$. A node
on level $\xi$ of the image of a tree gives a branch through the old tree in a further
extension. We shall need a form of the branch argument which takes account both of this
extension and of the two orderings just described.

### Systems and coherent choices

Suppose that $A$ is centered over $B$ by filters $F_i$, $i\in I$, where $|I|<\tau$.
An $A$-name for a tree of height $\xi$ and width at most $\tau$ determines in the
$B$-extension a system of relations. Put $x\,R_i\,y$ if the Boolean value of the assertion
that $x$ precedes $y$ in the tree belongs to $F_i$. Each relation is tree-like.
For each node and each lower level there is a predecessor on that level for some relation.

The **tree property for systems** at $(\tau,\xi)$ gives an $i_*\in I$ and
a cofinal set of nodes any two of which have a common $R_{i_*}$-upper bound.

The second principle concerns tree-like relations $R_i$ on ordinals below
$\xi$. **Coherent choices** are sets $G_\alpha\subseteq I$, for all sufficiently
large $\alpha$, satisfying the following two conditions.

1. If $\alpha<\gamma$ and $i\in G_\alpha\cap G_\gamma$, then $\alpha\,R_i\,\gamma$.
2. For each such $\alpha$ there is a finite list of increasing pairs such that $G_\alpha$
   contains every index whose relation contains all pairs on the list.

Apply the second principle to the chosen nodes in increasing order of
height. By tree-likeness, every increasing pair belongs to $R_{i_*}$.
For each $\alpha$ the filter $F_{i_*}$ contains the meet $y_\alpha$ of
the finitely many Boolean values on the list for $\alpha$. If $F_i$
contains both $y_\alpha$ and $y_\gamma$, then (2) puts $i$ in both
$G_\alpha$ and $G_\gamma$, and (1) gives the comparison for $\alpha<\gamma$.
Since the filters cover the quotient, $y_\alpha\wedge y_\gamma$ forces
this comparison. These compatible pieces give a branch. Repeating the
argument below each condition gives Boolean value one.

Call $(\tau,\xi)$ a **good pair** for $B$ if $\tau<\xi$, $\xi$ is regular and remains so,
every ground set of size less than $\xi$ is a partial image of $\tau$ in the Boolean
extension, and a presentation of $B$ satisfies both principles.

**Theorem 4.1.** *Suppose $\tau$ is infinite and $(\tau,\xi)$ is a good pair for $B$.
If $A$ is centered over $B$ by fewer than $\tau$ filters, $A$ preserves the regularity of
$\xi$ and gives a cofinal branch to every tree of height $\xi$ and width at most $\tau$.*

## 5. Successors of singular cardinals

Let $\nu$ be singular, $\eta=\operatorname{cf}(\nu)$ and
$\langle\kappa_i:i<\eta\rangle$ an increasing sequence cofinal in $\nu$.
Recall the two uses of an embedding in the argument of Magidor and Shelah. First take a
critical point above $\eta$ and a node in the image tree above $\sup j\mathbin{''}\nu^+$.
Code the predecessors at levels $j(\alpha)$ by ordinals below $j(\nu)$. On a cofinal set of
levels a single $j(\kappa_i)$ bounds the codes. Elementarity gives connections between the
corresponding old levels using a bounded set of labels. A second embedding with critical point
above this bound gives a branch through the resulting narrow system.

### The assertion at the limit

Fix $\eta<\kappa\leq\nu$. Let $A$ be the inverse limit of a system over $B$
indexed by a join-semilattice of size less than $\kappa$. Assume the backward
maps preserve joins of fewer than $\kappa$ elements. Suppose we have a cofinal
family of stages indexed, possibly with repetitions, by the ground model $\eta$.
Each of these stages is centered over $B$ by fewer than $\nu$ filters. For each
filter the Boolean values of membership must preserve nonempty meets of fewer
than $\kappa$ terms for sequences in the ground model.

We say that $\nu$ is **good singular** for $B$ if, for every such $\kappa$ and
system, every tree in $V^A$ of height $(\nu^+)^V$ and width at most $|\nu|$
has a cofinal branch.

This formulation includes the case in which $\nu$ has been collapsed. It also includes a
single sufficiently centered extension. In a proper inverse limit there may be $\nu$ filters
altogether. Retain the stage at which a comparison is witnessed as a rank. At each rank
there are fewer than $\nu$ labels. The first use of an embedding now bounds the rank as
well as the labels.

### Changing the order

Write $W$ for the forcing under consideration. The factorization needed to lift the embeddings
is available for an ordering $F$ on the same conditions with fewer comparisons. The identity
projects $F$ onto $W$. Consequently a tree given in $V^W$ can first be considered in $V^F$.

The relevant hypothesis on $F$ is [`IsSuitableAt`](../NoAronszajn/SingularSuccessors/CofinalBranches.lean).
It includes the strong limit assumption on $\nu$, preservation of the regularity of $\nu^+$,
a bound on short sequences, and suitable factorizations at cofinally many $a<\nu$.
For each such $a$ we need two factorizations, at $a$ and at a larger $t\leq\nu$,
allowing an auxiliary partial ordering satisfying the specified Knaster hypothesis.
The [generic ultrafilter condition](../NoAronszajn/SingularSuccessors/GenericUltrafilters.lean)
specifies the extra forcing and the preservation requirements.

In a [ranked tree](../NoAronszajn/SingularSuccessors/NarrowSystems.lean) one has fewer than
$\nu$ keys and, at each rank, fewer than $\nu$ labels. The assertion that a pair of levels
is read using a given key is upward closed in the rank. If two levels are read against a
common higher level with the same key and rank, a strengthening witnesses the connection
between the two lower levels at that rank. Suppose some condition forces that each pair of levels is connected by
some key at some rank. We seek a condition forcing a cofinal line with a
fixed label.

Once a set $L$ of labels is fixed, choose the next $a$ with $|L|<a$ and use
$a$ copies of the lifting forcing. The cut at $a$ gives the pigeonhole
argument, and the cut at $t$ bounds the levels of possible intersections
of different copies. This yields coherent choices and the required line.

Factor the projection as $F\longrightarrow E\longrightarrow W$.

1. The quotient of $F$ over $E$ is covered by at most $\nu$ linked pieces.
   After strengthening, any disagreement between two copies of the line
   can be witnessed below a fixed bound. Force a node above that bound onto
   the line. Two further decisions cannot disagree below this common node,
   so their nodes are comparable. This gives a line with the same label in the
   smaller extension. An arbitrary cofinal subset of the original branch
   need not descend. Coherent choices descend by the same argument.
2. From $E$ one works over the inverse limit in the definition of good singularity. The
   filters there give the groups of relations for the coherent choices. In the amalgamated
   forcing one argues that, if a branch cannot be obtained below a strengthening, the
   possible ranks can be excluded in succession at one level. The argument uses the
   [return hypotheses](../NoAronszajn/SingularSuccessors/AmalgamatedBranches.lean#L388 "TreeProperty.Posets.ReturnData"),
   including the bound on short sequences, preservation at cofinally many heights, absence
   of new $\nu$-sequences in the intermediate quotient, and lower bounds for the specified
   names for descending sequences with a common tag.

The second recursion has length $\operatorname{cf}(\nu)$ **in the extension**.
There may now be a new sequence cofinal in $\nu$ of length less than
$\eta=(\operatorname{cf}\nu)^V$. At each proper initial segment the rank
indices used so far are bounded in $\eta$. The lower-bound hypothesis applies
to names for descending sequences of these lengths.

## 6. The iteration

From Fact 1.1 choose an increasing sequence $\langle s(\alpha):\alpha<T\rangle$ of
inaccessible cardinals carrying the measures and size functions of §1, with
$s(\alpha)>|\alpha|$. An inaccessible $t<T$ is **eligible** if $s(\alpha)<t$ for
$\alpha<t$. Order the pairs $i=(t,d)$ lexicographically, where $t$ is eligible and
$d<t$ is an uncountable cardinal. Write

$$
 W_i=P_i*\dot Q_i,\qquad B_i=\mathrm{RO}(W_i),
$$

where $P_i$ is the part of the iteration strictly before $i$. A support has fewer than
$t$ members at indices with first coordinate less than $t$, for each eligible $t$.
The base $B_i$ is used for a run of length $d$ at $t$ when $d$ is regular.

### The cardinals at an index

Assign to $i$ a sequence of places of order type $1+d+\omega$. At a place $p$ take
$b_p<a_p<\xi_p$ from the sequence $s$. The triples increase strictly from place to place
and from index to index. All the cardinals at $i$ lie strictly between $t$ and the next
eligible cardinal, if there is one.

The first $\xi_p$ is denoted by $\theta_i$. Call the remaining $\xi_p$ the **heights**.
The first $d$ heights form the row and are the cardinals $|H_\alpha|$ of §3. The third
height after the row is the length $a_i$ of $B_i$. Write $\nu_i$ for the supremum of
all the heights, and $b_i$ for the first $b_p$.

The predecessor $\tau_p$ of a height $\xi_p$ is $\xi_q$ if $q$ immediately precedes $p$.
Otherwise put $\tau_p=\mu^+$, where $\mu=\sup_{q<p}\xi_q$. In the latter case there
are two obligations, one at $\mu^+$ and one at $\xi_p$.

### The dependence of the factors

For each place $p$ prepare $\xi_p$ over $P_i$ and the earlier preparations. The preparation
$L_p$ has a Cohen part with conditions of size less than $b_p$ and a lottery iteration with
Easton support. At appropriate inaccessible $c$ between $a_p$ and $\xi_p$ the lottery ranges
over names for directed closed orders with a prescribed size bound. That bound is supplied
by the Menas function. A stage sees preceding lottery stages, the Cohen part below $c$ and
all earlier preparations.

At each height put a Mitchell forcing $M(\beta,\tau_p,\xi_p)$ beside the preparations.
It is defined over $P_i$ and the preparations strictly before $p$. If $q$ is the immediate
predecessor of $p$, use $\beta=a_q$. If there is no such predecessor, take $q$ to be the
first place and again use $a_q$. The names in the Cohen part use only $P_i$ and the
preparations strictly before $q$.

Use full support both in the iteration of the preparations and in the product
of the Mitchell forcings, retaining the support restrictions within each factor.
The preparations are successive. The names defining each Mitchell forcing use no
earlier Mitchell generic.

**Lemma 6.1.** *At each index $i$ the following hold.*

1. *$|P_i|<b_i$, and $\dot Q_i$ is forced to be directed closed for families of cardinality
   less than $b_i$.*
2. *At $c=\theta_i$ and at each height $c$ there is a projection to $W_i$ from the product of
   a forcing closed under descending sequences of length less than $c$ and a forcing with
   the $c$-chain condition. In particular the regularity of $c$ is preserved.*
3. *The part over which the Mitchell forcing at $\xi_p$ is defined has size less than $a_p$.*

For (2) put each preparation and each collapse at its own place, and put a Cohen coordinate
of width $a_q$ at $q$. Under uniform comparison the steps beyond the cut are closed. Up to
the cut one uses the $\Delta$-system argument. For the preparation at the cut, the sizes of
the supports need not have a common bound below $c$. A normal measure is used to press down
the part below the stage in question. These factorizations will be needed cofinally often
below a singular cardinal.

## 7. Verification at the heights

### Preparation and lifting

Fix $p$ and let $\xi=\xi_p$. Write $M$ for the earlier forcing together with the
preparations before $p$, and $L$ for the preparation at $p$. Present $\dot Q$ over
$M*L$ by fewer than $T$ names. We use the following [form of directed closure](../NoAronszajn/Forcing/TwoStepIterations.lean#L193-L199).
Fix a ground model family $(\dot q_i:i\in I)$ of these names with $|I|<\xi$ and a name
$\dot A$ for a subset of $I$. If $\{\dot q_i:i\in\dot A\}$ is forced to be directed,
there must be a single name $\dot q$ in the presentation such that
$r\Vdash\dot q\leq\dot q_i$ whenever $r\Vdash i\in\dot A$.
In particular, the same $\dot q$ must work at incompatible conditions.

Choose the ground model measure so that $j(f)(\xi)$ is large enough for $\dot Q$.
At stage $\xi$ of $j(L)$ the preceding generic includes the generic for $L$.
Choose the forcing named by $\dot Q$ in the lottery and take a lower bound
for the image of the filter as master condition. The Menas function need
only bound the size of the forcing.

The subsequent Cohen factors of width $a_p$ are too narrow for this
argument, and the next collapse depends on them. Require comparisons of
the subsequent conditions to hold uniformly over all conditions in those
Cohen factors. This order has the required lower bounds over $M*L$. After absorbing it
we must recover a branch for the original order.

### The branch argument

A point above the image of all the old levels of a system need not use the same relation
at every level. Its predecessors give pieces of branches, one for each relation, which
together cover the levels. The descent argument keeps a cover until the last step.

**Theorem 7.1.** *Under the presentation hypotheses at a prepared height, a cover by fewer
than $\tau$ pieces descends through the residual forcing with fewer than $\tau$ pieces.
On passing from uniform to actual comparison and removing the tail, one obtains a cover
of all sufficiently high levels by fewer than $\xi$ pieces.*

For the second assertion take two uniform extensions compatible in the
actual ordering. For each relation, strengthen the two conditions to force
incompatible decisions whenever possible. If no such strengthening exists,
the common possibilities give a piece of a branch in the smaller extension.

A fresh Cohen bit in the preparation chooses between the two uniform extensions. Repeat
this construction on a binary tree of height $b_p$. The Cohen subsets give $\xi$ paths,
and lower bounds along them can be taken. On a fixed sufficiently high level, two of the
paths decide the same node for the same relation. At their first divergence the incompatible
case for that relation is impossible. The piece obtained in the other case contains the
node. Varying the level gives the cover. The residual forcing is handled by the analogous
construction at the width of the Mitchell forcing itself.

At successive splittings separate the small supports outside a common root. The conditions attached to a path are then compatible
with those used at all sufficiently late splittings. Also the new narrow Cohen factors
belong with the companion, while the factors of width $a_p$ belong with the separately
closed forcing. Both must still be removed. For the last quotient, use the literal
condition as a colour. Two compatible colours which occur in the quotient can be
merged there. For partial functions one takes the union, then fills the missing
entries. A bound on disagreements for pairs of colours gives the cofinal branch.
The same argument with equality of colours applies to the linked pieces in §5.

**Theorem 7.2.** *For each height $\xi_p$ of $i$ the pair $(\tau_p,\xi_p)$ is good for $B_i$.*

The [presentation theorem](../NoAronszajn/PreparedCardinals/PrinciplesAtAPreparedCardinal.lean)
requires bounds on the possible answers to fewer than $\tau_p$ questions about disagreements.
At an inaccessible predecessor the chain condition and the closed factor give these bounds.
For $\tau_p=\mu^+$ divide the questions into $\operatorname{cf}(\mu)$ sets of size less
than $\mu$. Use a different cut of Lemma 6.1 for each set. This verifies the relevant
base and level hypotheses in addition to the bound on the size of the earlier forcing.

### Limits of heights

**Theorem 7.3.** *Let $p$ be a place whose predecessors form a nonempty set with no
last member. Then $\mu=\sup_{q<p}\xi_q$ is good singular for $B_i$.*

Compare all the collapse coordinates uniformly over their Cohen parts. In the resulting
ordering the factors outside the preparations depend only on $P_i$ and the relevant
preparations. At a cut $\xi_h<\mu$ beyond the extra Cohen place, take $a=\xi_h$
and $t=\xi_{h+1}$. Use the measure at $\xi_{h+3}$. The Cohen factor of width
strictly between $a$ and $t$ serves $h+2$ and has size below the critical point.
The new factors of small width have the requisite chain condition, and those of
large width have the requisite closure. The uniform ordering is therefore suitable.
The two descent arguments of §5 give the assertion for the actual base.

### Bridges

Let $k=(t',d')$ and $i=(t,d)$ with $t'<t$. The requirements at the separate indices
leave open the successor of $\nu_k$ and the interval from it to $\theta_i$. Place the
additional forcing

$$
 \dot R=M(\beta,\nu_k^+,\theta_i)
$$

beside $\dot Q_i$ over $P_i$ and let $A$ be the completion of $P_i*(\dot Q_i\times\dot R)$.
The Cohen part of $\dot R$ has the width and the dependence of an old Cohen coordinate.
More precisely, number the heights following the row of $k$ from zero. The length is at
height 2, the factorization is at height 3 and the width comes from the place of height 4.
This leaves room to protect the subsets of $a_k$.

**Theorem 7.4.** *For the bridge algebra $A$ the following hold.*

1. *The heights following the row of $k$ are preserved, and successive ones form good pairs.*
2. *$\nu_k$ is good singular.*
3. *$(\nu_k^+,\theta_i)$ is a good pair.*
4. *$\theta_i$ is preserved and forms a good pair with the first height of $i$.*

The old heights are treated by separating the Cohen part of the bridge and verifying the
lower-bound condition on the remaining forcing. At $\theta_i$ use the preparation at the
first place of $i$. At the first height use Theorem 7.2 with the additional forcing beside it.

To see absorption let $C$ be a small extension of $A$ in the sense of §3, good through
$a_k$. Up to the first height of $i$, a ground model regular cardinal above $a_k$ lies
in a collapsed interval, is the upper end of a good pair, or is $\nu_k^+$. In the second
case use Theorem 4.1. In the third use Theorem 7.4(2) with the filters from a dense set
for the quotient. Above the first height return to $B_i$. The quotient of $A$ over
$B_i$ has density at most $\theta_i$, so at most $\theta_i$ filters are needed over
$B_i$. Theorems 7.2 and 7.3 apply. The map from $B_i$ to $A$ is injective and adds
no subsets of $a_k$. This proves exactly the absorption required for the amalgams of §3.

## 8. Conclusion

Let $\delta<T$ be regular uncountable and $t>\delta$ eligible. Use the index $(t,\delta)$.
The indices with first coordinate less than $t$ give the root forcing of §3. The remaining
indices through $(t,\delta)$ give its directed closed second factor. The bridges provide
the absorbing extensions. At each limit of the row, Theorem 7.3 applies to its supremum.
Theorems 7.2 and 7.3 handle the subsequent heights and limits. At a proper initial segment
we need only the cofinal map into $t$ given by the limit argument. Its ground model index
may have been collapsed earlier.

Finally we need a condition in the terminal forcing. Choose an eligible $t$,
put $i=(t,\omega_1)$ and let $\lambda$ be its first height. By Theorem 7.2
every ordinal below $\lambda$ is a partial image of $\theta_i$ over $B_i$.
Forcing with finite sequences from $\theta_i$ beside $W_i$ makes $\theta_i$
countable. This gives alternative (1) of §2 through $\lambda$. Above
$\lambda$ apply the preceding argument, since the extension is centered
over $B_i$ by at most $\theta_i$ filters. The resulting nonzero algebra
supplies the first condition.

Theorems 3.1 and 3.2 now give the hypotheses of Theorem 2.2. The
[well-founded elementary substructure](../NoAronszajn/BooleanModels/WellFoundedModel.lean)
and its [collapse](../NoAronszajn/ModelsOfZFC/SmallModels.lean#L155)
yield the [countable transitive model](../NoAronszajn/Conclusion/MainTheorem.lean#L150).
$\square$

## 9. Dictionary

The Lean files usually write $\kappa$ for $T$. The links below point to the
declarations in this revision. See also the [chapter index](CHAPTERS.md).

### Forcing

| Argument | Lean declarations |
| --- | --- |
| projection | [`Posets.Projection`](../NoAronszajn/Forcing/SystemsAndTrees.lean#L262 "TreeProperty.Posets.Projection") |
| P-name for a partial ordering | [`Iterations.PosetName`](../NoAronszajn/Forcing/TwoStepIterations.lean#L157 "TreeProperty.Iterations.PosetName") |
| two-step iteration P ∗ Q̇ | [`PosetName.TwoStep`](../NoAronszajn/Forcing/TwoStepIterations.lean#L203 "TreeProperty.Iterations.PosetName.TwoStep") |
| directed closure below $a$ | [`PosetName.IsDirectedClosed`](../NoAronszajn/Forcing/TwoStepIterations.lean#L197 "TreeProperty.Iterations.PosetName.IsDirectedClosed") |
| an extension adds no new subsets of a | [`StageMaps.AddsNoSubsets`](../NoAronszajn/BooleanModels/NoNewSubsets.lean#L293 "TreeProperty.StageMaps.AddsNoSubsets") |
| the regularity of a cardinal is preserved | [`TreeProperty.PreservesRegular`](../NoAronszajn/Forcing/ChainConditions.lean#L544 "TreeProperty.PreservesRegular") |
| centered over B, the filters are complete | [`TreeProperty.Centering`](../NoAronszajn/BooleanExtensions/CenteredExtensions.lean#L94 "TreeProperty.Centering")<br>[`Centering.IsComplete`](../NoAronszajn/BooleanExtensions/CenteredExtensions.lean#L119 "TreeProperty.Centering.IsComplete") |
| a dense set for the quotient C/B | [`StageMaps.IsDenseOver`](../NoAronszajn/BooleanModels/NoNewSubsets.lean#L410 "TreeProperty.StageMaps.IsDenseOver") |

### §1

| Argument | Lean declarations |
| --- | --- |
| Vopěnka cardinal | [`NoAronszajn.IsVopenka`](../NoAronszajn/Statement.lean#L35 "NoAronszajn.IsVopenka") |
| the conclusion | [`NoAronszajn.ZFC`](../NoAronszajn/Statement.lean#L66 "NoAronszajn.ZFC")<br>[`NoAronszajn.NoAronszajnTreesAboveOmega1`](../NoAronszajn/Statement.lean#L178 "NoAronszajn.NoAronszajnTreesAboveOmega1") |
| Fact 1.1 | [`TreeProperty.exists_anticipatesBelow`](../NoAronszajn/LargeCardinals/CardinalsWithMeasures.lean#L212 "TreeProperty.exists_anticipatesBelow") |
| Fact 1.2 | [`TreeProperty.exists_typeEmbedding`](../NoAronszajn/LargeCardinals/VopenkaPrinciple.lean#L630 "TreeProperty.exists_typeEmbedding") |

### §2

| Argument | Lean declarations |
| --- | --- |
| the Boolean value of "C is good at d" | [`TreeProperty.goodVal`](../NoAronszajn/BooleanModels/Goodness.lean#L430 "TreeProperty.goodVal") |
| good up to a | [`Goodness.IsGoodUpTo`](../NoAronszajn/BooleanModels/Goodness.lean#L515 "TreeProperty.Goodness.IsGoodUpTo") |
| goodness under homomorphisms, Lemma 2.1 | [`TreeProperty.goodVal_map`](../NoAronszajn/BooleanModels/Goodness.lean#L435 "TreeProperty.goodVal_map")<br>[`IsGoodUpTo.map`](../NoAronszajn/BooleanModels/Goodness.lean#L521 "TreeProperty.Goodness.IsGoodUpTo.map") |
| Theorem 2.2 | [`TreeProperty.ThreeProperties`](../NoAronszajn/BooleanModels/ThreeProperties.lean#L102 "TreeProperty.ThreeProperties")<br>[`ThreeProperties.exists_model`](../NoAronszajn/BooleanModels/ThreeProperties.lean#L115 "TreeProperty.ThreeProperties.exists_model") |
| witnesses and the choice of ultrafilter | [`BV.witness`](../NoAronszajn/BooleanModels/WellFoundedModel.lean#L87 "TreeProperty.BV.witness")<br>[`BV.leastAt_dense`](../NoAronszajn/BooleanModels/WellFoundedModel.lean#L52 "TreeProperty.BV.leastAt_dense")<br>[`BV.ranked_ultra`](../NoAronszajn/BooleanModels/WellFoundedModel.lean#L66 "TreeProperty.BV.ranked_ultra") |
| the elementary substructure and its collapse | [`BV.wellFounded_submodel`](../NoAronszajn/BooleanModels/WellFoundedModel.lean#L102 "TreeProperty.BV.wellFounded_submodel")<br>[`ZFC.elementary`](../NoAronszajn/ModelsOfZFC/SmallModels.lean#L107 "NoAronszajn.ZFC.elementary")<br>[`ZFC.collapse`](../NoAronszajn/ModelsOfZFC/SmallModels.lean#L155 "NoAronszajn.ZFC.collapse") |

### §3

| Argument | Lean declarations |
| --- | --- |
| the bases | [`TerminalForcing.BaseSystem`](../NoAronszajn/TerminalForcing/Conditions.lean#L108 "TreeProperty.TerminalForcing.BaseSystem") |
| conditions, extensions | [`TerminalForcing.Condition`](../NoAronszajn/TerminalForcing/Conditions.lean#L221 "TreeProperty.TerminalForcing.Condition")<br>[`TerminalForcing.Extension`](../NoAronszajn/TerminalForcing/Conditions.lean#L127 "TreeProperty.TerminalForcing.Extension") |
| the admissibility of a condition | [`TerminalForcing.IsConditionAlgebra`](../NoAronszajn/TerminalForcing/Conditions.lean#L214 "TreeProperty.TerminalForcing.IsConditionAlgebra")<br>[`TreeProperty.IsAdmissible`](../NoAronszajn/BooleanExtensions/Amalgams.lean#L440 "TreeProperty.IsAdmissible") |
| a condition decides a set | [`Condition.Decides`](../NoAronszajn/TerminalForcing/DecidingDenseSets.lean#L107 "TreeProperty.TerminalForcing.Condition.Decides") |
| Theorem 3.1 and the construction of an extension | [`TerminalForcing.IsRich`](../NoAronszajn/TerminalForcing/DecidingDenseSets.lean#L125 "TreeProperty.TerminalForcing.IsRich")<br>[`RunAt.decide`](../NoAronszajn/TerminalForcing/DecidingDenseSets.lean#L393 "TreeProperty.TerminalForcing.RunAt.decide")<br>[`HasRuns.isRich`](../NoAronszajn/TerminalForcing/DecidingDenseSets.lean#L498 "TreeProperty.TerminalForcing.HasRuns.isRich") |
| Theorem 3.2 | [`IsRich.threeProperties`](../NoAronszajn/TerminalForcing/DecidingDenseSets.lean#L248 "TreeProperty.TerminalForcing.IsRich.threeProperties") |
| what is needed for a run | [`TerminalForcing.RunAt`](../NoAronszajn/TerminalForcing/Candidates.lean#L94 "TreeProperty.TerminalForcing.RunAt") |
| candidates | [`TerminalForcing.Candidate`](../NoAronszajn/TerminalForcing/Candidates.lean#L244 "TreeProperty.TerminalForcing.Candidate") |
| absorbing between a and ξ, an absorbing extension | [`TreeProperty.Absorbs`](../NoAronszajn/BooleanExtensions/Amalgams.lean#L508 "TreeProperty.Absorbs")<br>[`TreeProperty.AbsorbingExtension`](../NoAronszajn/BooleanExtensions/Amalgams.lean#L515 "TreeProperty.AbsorbingExtension") |
| the product of the amalgams | [`RunAt.productStage`](../NoAronszajn/TerminalForcing/Candidates.lean#L290 "TreeProperty.TerminalForcing.RunAt.productStage") |
| (X↾x, ξ) is a condition | [`TerminalForcing.exists_condition_extending`](../NoAronszajn/TerminalForcing/Conditions.lean#L331 "TreeProperty.TerminalForcing.exists_condition_extending") |
| the bound f(t) | [`RunAt.exists_bound`](../NoAronszajn/TerminalForcing/Candidates.lean#L363 "TreeProperty.TerminalForcing.RunAt.exists_bound") |
| the map from $X_{\alpha+1}$ to $X_\alpha$ | [`OneStep.exists_step`](../NoAronszajn/TerminalForcing/OneStep.lean#L340 "TreeProperty.OneStep.exists_step") |
| the products and their operations, as constants for Fact 1.2 | [`OneStep.DataAt`](../NoAronszajn/TerminalForcing/ActionOfAnEmbedding.lean#L123 "TreeProperty.OneStep.DataAt")<br>[`OneStep.StepConstant`](../NoAronszajn/TerminalForcing/ActionOfAnEmbedding.lean#L147 "TreeProperty.OneStep.StepConstant") |
| the master condition for all candidates | [`OneStep.exists_masterCondition`](../NoAronszajn/TerminalForcing/PlacesForRuns.lean#L156 "TreeProperty.OneStep.exists_masterCondition")<br>[`OneStep.exists_agree_below`](../NoAronszajn/TerminalForcing/PlacesForRuns.lean#L177 "TreeProperty.OneStep.exists_agree_below") |
| lifting rows to the limit | [`StageMaps.IsFineNormal.exists_lift`](../NoAronszajn/BooleanExtensions/InverseSystems.lean#L114 "TreeProperty.StageMaps.IsFineNormal.exists_lift")<br>[`InverseLimits.Continuous.liftRows`](../NoAronszajn/BooleanModels/InverseLimits.lean#L342 "TreeProperty.InverseLimits.Continuous.liftRows") |
| all steps at one cardinal t | [`TerminalForcing.exists_place_with_steps`](../NoAronszajn/TerminalForcing/PlacesForRuns.lean#L400 "TreeProperty.TerminalForcing.exists_place_with_steps") |
| what is required of the bases | [`TerminalForcing.AllowsRun`](../NoAronszajn/TerminalForcing/PlacesForRuns.lean#L220 "TreeProperty.TerminalForcing.AllowsRun")<br>[`TerminalForcing.HasPlacesForRuns`](../NoAronszajn/TerminalForcing/PlacesForRuns.lean#L451 "TreeProperty.TerminalForcing.HasPlacesForRuns") |
| the model from the terminal forcing | [`HasPlacesForRuns.exists_model`](../NoAronszajn/TerminalForcing/PlacesForRuns.lean#L461 "TreeProperty.TerminalForcing.HasPlacesForRuns.exists_model") |

### §4

| Argument | Lean declarations |
| --- | --- |
| M(β,τ,ξ), its two coordinates | [`MitchellParameters.forcing`](../NoAronszajn/MitchellForcing/TheForcing.lean#L134 "TreeProperty.MitchellParameters.forcing")<br>[`MitchellParameters.cohen`](../NoAronszajn/MitchellForcing/TheForcing.lean#L108 "TreeProperty.MitchellParameters.cohen")<br>[`MitchellParameters.second`](../NoAronszajn/MitchellForcing/TheForcing.lean#L127 "TreeProperty.MitchellParameters.second") |
| the cardinals between τ and ξ are collapsed | [`MitchellParameters.collapses`](../NoAronszajn/MitchellForcing/TheForcing.lean#L219 "TreeProperty.MitchellParameters.collapses") |
| the lifting of an embedding | [`Iterations.EmbeddingLifts`](../NoAronszajn/MitchellForcing/LiftingEmbeddings.lean#L155 "TreeProperty.Iterations.EmbeddingLifts") |
| the tree property for systems | [`TreeProperty.TreePropertyForSystems`](../NoAronszajn/Forcing/SystemsAndTrees.lean#L138 "TreeProperty.TreePropertyForSystems") |
| coherent choices | [`Iterations.CoherentChoicesAt`](../NoAronszajn/Forcing/BranchLemmas.lean#L194 "TreeProperty.Iterations.CoherentChoicesAt") |
| good pair | [`Centering.IsGoodPair`](../NoAronszajn/BooleanExtensions/CoherentChoices.lean#L568 "TreeProperty.Centering.IsGoodPair") |
| Theorem 4.1 | [`Centering.preservesRegular`](../NoAronszajn/BooleanExtensions/CenteredExtensions.lean#L301 "TreeProperty.Centering.preservesRegular")<br>[`Centering.treesVal_eq_top`](../NoAronszajn/BooleanExtensions/CoherentChoices.lean#L583 "TreeProperty.Centering.treesVal_eq_top") |

### §5

| Argument | Lean declarations |
| --- | --- |
| good singular cardinal | [`TreeProperty.IsGoodSingular`](../NoAronszajn/BooleanExtensions/GoodLimits.lean#L127 "TreeProperty.IsGoodSingular") |
| a single extension | [`IsGoodSingular.of_centering`](../NoAronszajn/BooleanExtensions/GoodLimits.lean#L331 "TreeProperty.IsGoodSingular.of_centering") |
| F factors at a | [`Posets.FactorsUpToProjection`](../NoAronszajn/Forcing/NamesAndQuotients.lean#L382 "TreeProperty.Posets.FactorsUpToProjection") |
| suitable at ν, what follows from it | [`Posets.IsSuitableAt`](../NoAronszajn/SingularSuccessors/CofinalBranches.lean#L448 "TreeProperty.Posets.IsSuitableAt")<br>[`IsSuitableAt.coherentChoices`](../NoAronszajn/SingularSuccessors/CofinalBranches.lean#L457 "TreeProperty.Posets.IsSuitableAt.coherentChoices")<br>[`IsSuitableAt.someRankHasBranch`](../NoAronszajn/SingularSuccessors/CofinalBranches.lean#L466 "TreeProperty.Posets.IsSuitableAt.someRankHasBranch") |
| ranked trees, they have cofinal branches | [`TreeProperty.RankedTree`](../NoAronszajn/SingularSuccessors/NarrowSystems.lean#L86 "TreeProperty.RankedTree")<br>[`TreeProperty.SomeRankHasBranch`](../NoAronszajn/SingularSuccessors/NarrowSystems.lean#L124 "TreeProperty.SomeRankHasBranch") |
| linked descent to the intermediate order | [`SomeRankHasBranch.descend`](../NoAronszajn/SingularSuccessors/NarrowSystems.lean#L130 "TreeProperty.SomeRankHasBranch.descend") |
| return via amalgamation and closure | [`ReturnData.isGoodSingular`](../NoAronszajn/SingularSuccessors/GoodSingularCardinals.lean#L72 "TreeProperty.Posets.ReturnData.isGoodSingular") |
| good singular cardinals from suitable orderings | [`Division.isGoodSingular`](../NoAronszajn/SingularSuccessors/GoodSingularCardinals.lean#L116 "TreeProperty.FullSupportIteration.Division.isGoodSingular") |

### §6

| Argument | Lean declarations |
| --- | --- |
| the sequence s, eligible cardinals | [`GlobalIteration.Parameters`](../NoAronszajn/GlobalIteration/Parameters.lean#L85 "TreeProperty.GlobalIteration.Parameters")<br>[`Parameters.IsEligible`](../NoAronszajn/GlobalIteration/Parameters.lean#L126 "TreeProperty.GlobalIteration.Parameters.IsEligible") |
| index | [`GlobalIteration.SmallIndex`](../NoAronszajn/GlobalIteration/Parameters.lean#L182 "TreeProperty.GlobalIteration.SmallIndex") |
| the cardinals b_p < a_p < ξ_p of a place | [`SmallIndex.prep`](../NoAronszajn/GlobalIteration/Parameters.lean#L302 "TreeProperty.GlobalIteration.SmallIndex.prep") |
| the length a_i, the supremum ν_i | [`SmallIndex.length`](../NoAronszajn/GlobalIteration/Parameters.lean#L363 "TreeProperty.GlobalIteration.SmallIndex.length")<br>[`SmallIndex.supHeights`](../NoAronszajn/GlobalIteration/Parameters.lean#L367 "TreeProperty.GlobalIteration.SmallIndex.supHeights") |
| the predecessor of a height | [`IndexData.pred`](../NoAronszajn/GlobalIteration/PlacesAndHeights.lean#L175 "TreeProperty.PartialMemory.IndexData.pred") |
| iterations with memory | [`TreeProperty.UniformIteration`](../NoAronszajn/PreparedCardinals/UniformIterations.lean#L151 "TreeProperty.UniformIteration") |
| the preparation of a cardinal | [`PartialMemory.Preparation`](../NoAronszajn/PreparedCardinals/PreparationOfACardinal.lean#L100 "TreeProperty.PartialMemory.Preparation")<br>[`Preparation.iteration`](../NoAronszajn/PreparedCardinals/PreparationOfACardinal.lean#L191 "TreeProperty.PartialMemory.Preparation.iteration") |
| the preparations, one after the other | [`IndexData.line`](../NoAronszajn/GlobalIteration/PlacesAndHeights.lean#L308 "TreeProperty.PartialMemory.IndexData.line") |
| the forcing Q̇_i over a given P, for all P at the same time | [`IndexData.name`](../NoAronszajn/GlobalIteration/ForcingAtAnIndex.lean#L731 "TreeProperty.PartialMemory.IndexData.name")<br>[`IndexData.forcing`](../NoAronszajn/GlobalIteration/ForcingAtAnIndex.lean#L755 "TreeProperty.PartialMemory.IndexData.forcing") |
| the global iteration, P_i, W_i | [`Parameters.iteration`](../NoAronszajn/GlobalIteration/TheIteration.lean#L93 "TreeProperty.GlobalIteration.Parameters.iteration")<br>[`SmallIndex.IterationBelow`](../NoAronszajn/GlobalIteration/TheIteration.lean#L105 "TreeProperty.GlobalIteration.SmallIndex.IterationBelow")<br>[`SmallIndex.IterationUpTo`](../NoAronszajn/GlobalIteration/TheIteration.lean#L108 "TreeProperty.GlobalIteration.SmallIndex.IterationUpTo") |
| Lemma 6.1(1) | [`SmallIndex.prior_lt_b`](../NoAronszajn/GlobalIteration/TheIteration.lean#L157 "TreeProperty.GlobalIteration.SmallIndex.prior_lt_b")<br>[`IndexData.name_directedClosed`](../NoAronszajn/GlobalIteration/ForcingAtAnIndex.lean#L748 "TreeProperty.PartialMemory.IndexData.name_directedClosed") |
| Lemma 6.1(2) | [`Continuation.factorsBeside`](../NoAronszajn/GlobalIteration/FactoringAtAPlace.lean#L346 "TreeProperty.PartialMemory.IndexData.Surroundings.Continuation.factorsBeside") |
| Lemma 6.1(3) | [`IndexData.card_before_lt`](../NoAronszajn/GlobalIteration/PlacesAndHeights.lean#L346 "TreeProperty.PartialMemory.IndexData.card_before_lt") |

### §7

| Argument | Lean declarations |
| --- | --- |
| the lifting through a preparation | [`Preparation.exists_lifting`](../NoAronszajn/PreparedCardinals/LiftingThroughAPreparation.lean#L541 "TreeProperty.PartialMemory.Preparation.exists_lifting") |
| Menas functions | [`SizeFunction.AnticipatesBelow`](../NoAronszajn/LargeCardinals/Measures.lean#L242 "TreeProperty.SizeFunction.AnticipatesBelow") |
| pieces of branches which cover a system | [`BranchLemmas.CoveringPieces`](../NoAronszajn/MitchellForcing/LiftingEmbeddings.lean#L104 "TreeProperty.BranchLemmas.CoveringPieces") |
| uniform comparison | [`PreparedCardinal.UniformComparison`](../NoAronszajn/PreparedCardinals/BranchLemma.lean#L136 "TreeProperty.PreparedCardinal.UniformComparison") |
| Theorem 7.1, the two steps, the hypothesis for coherent choices | [`PreparedCardinal.exists_covers_of_fst`](../NoAronszajn/PreparedCardinals/BranchLemma.lean#L1312 "TreeProperty.PreparedCardinal.exists_covers_of_fst")<br>[`PreparedCardinal.exists_covers_of_uniform`](../NoAronszajn/PreparedCardinals/BranchLemma.lean#L1375 "TreeProperty.PreparedCardinal.exists_covers_of_uniform")<br>[`CoverOfBase.squareKeepsCofinality`](../NoAronszajn/PreparedCardinals/BranchLemma.lean#L413 "TreeProperty.PreparedCardinal.CoverOfBase.squareKeepsCofinality") |
| fewer than τ questions have fewer than τ answers | [`PreparedCardinal.LeavesFewAnswers`](../NoAronszajn/PreparedCardinals/FewAnswers.lean#L88 "TreeProperty.PreparedCardinal.LeavesFewAnswers")<br>[`Levels.leavesFewAnswers`](../NoAronszajn/PreparedCardinals/FewAnswers.lean#L182 "TreeProperty.PreparedCardinal.Levels.leavesFewAnswers") |
| literal compatibility and the bound on disagreements | [`Iterations.GroundPresentation`](../NoAronszajn/MitchellForcing/PresentationsInTheGroundModel.lean#L84 "TreeProperty.Iterations.GroundPresentation")<br>[`literalColors`](../NoAronszajn/PreparedCardinals/LiftedEmbedding.lean#L114 "TreeProperty.literalColors")<br>[`early_of_presentation`](../NoAronszajn/PreparedCardinals/LiftedEmbedding.lean#L128 "TreeProperty.early_of_presentation")<br>[`Posets.QuotientColoring.early_of_bound`](../NoAronszajn/Forcing/BranchLemmas.lean#L528 "TreeProperty.Posets.QuotientColoring.early_of_bound") |
| companion | [`PreparedCardinal.IsCompanion`](../NoAronszajn/PreparedCardinals/LiftedEmbedding.lean#L429 "TreeProperty.PreparedCardinal.IsCompanion") |
| the pair of a prepared cardinal | [`Preparation.principles_of_presentation`](../NoAronszajn/PreparedCardinals/PrinciplesAtAPreparedCardinal.lean#L248 "TreeProperty.PartialMemory.Preparation.principles_of_presentation") |
| Theorem 7.2, for the forcing at one index, for B_i | [`IndexData.isGoodPair`](../NoAronszajn/GoodCardinals/GoodPairsAtAnIndex.lean#L249 "TreeProperty.PartialMemory.IndexData.isGoodPair")<br>[`SmallIndex.isGoodPair_height`](../NoAronszajn/Conclusion/IterationAndBridges.lean#L110 "TreeProperty.GlobalIteration.SmallIndex.isGoodPair_height") |
| Theorem 7.3, for the forcing at one index, for B_i | [`IndexData.isGoodSingular`](../NoAronszajn/GoodCardinals/SupremaOfHeights.lean#L546 "TreeProperty.PartialMemory.IndexData.isGoodSingular")<br>[`SmallIndex.isGoodSingular_supBefore`](../NoAronszajn/Conclusion/IterationAndBridges.lean#L121 "TreeProperty.GlobalIteration.SmallIndex.isGoodSingular_supBefore") |
| the heights in the row form a good sequence | [`TreeProperty.IsGoodSequence`](../NoAronszajn/BooleanExtensions/GoodSequences.lean#L83 "TreeProperty.IsGoodSequence")<br>[`SmallIndex.isGoodSequence`](../NoAronszajn/Conclusion/IterationAndBridges.lean#L152 "TreeProperty.GlobalIteration.SmallIndex.isGoodSequence") |
| the bridge Ṙ, P_i ∗ (Q̇_i × Ṙ) | [`SmallIndex.bridge`](../NoAronszajn/Conclusion/IterationAndBridges.lean#L310 "TreeProperty.GlobalIteration.SmallIndex.bridge")<br>[`SmallIndex.WithBridge`](../NoAronszajn/Conclusion/IterationAndBridges.lean#L322 "TreeProperty.GlobalIteration.SmallIndex.WithBridge") |
| Theorem 7.4(1) and (2) | [`SmallIndex.isGoodPair_bridge_old`](../NoAronszajn/Conclusion/IterationAndBridges.lean#L353 "TreeProperty.GlobalIteration.SmallIndex.isGoodPair_bridge_old")<br>[`SmallIndex.isGoodSingular_bridge`](../NoAronszajn/Conclusion/IterationAndBridges.lean#L365 "TreeProperty.GlobalIteration.SmallIndex.isGoodSingular_bridge") |
| Theorem 7.4(3) | [`SmallIndex.isGoodPair_bridge`](../NoAronszajn/Conclusion/IterationAndBridges.lean#L376 "TreeProperty.GlobalIteration.SmallIndex.isGoodPair_bridge") |
| Theorem 7.4(4), and the cardinals above θ_i | [`SmallIndex.isGoodBetween_above`](../NoAronszajn/Conclusion/IterationAndBridges.lean#L246 "TreeProperty.GlobalIteration.SmallIndex.isGoodBetween_above") |
| A is absorbing | [`SmallIndex.bridge_absorbs`](../NoAronszajn/Conclusion/IterationAndBridges.lean#L398 "TreeProperty.GlobalIteration.SmallIndex.bridge_absorbs")<br>[`SmallIndex.exists_absorbingExtension`](../NoAronszajn/Conclusion/IterationAndBridges.lean#L436 "TreeProperty.GlobalIteration.SmallIndex.exists_absorbingExtension") |

### §8

| Argument | Lean declarations |
| --- | --- |
| the bases have all required properties | [`SmallIndex.hasPlacesForRuns`](../NoAronszajn/Conclusion/IterationAndBridges.lean#L528 "TreeProperty.GlobalIteration.SmallIndex.hasPlacesForRuns") |
| the first condition | [`SmallIndex.isAdmissible_first`](../NoAronszajn/Conclusion/IterationAndBridges.lean#L557 "TreeProperty.GlobalIteration.SmallIndex.isAdmissible_first") |
| the countable well-founded model | [`wellFoundedModel_of_vopenka`](../NoAronszajn/Conclusion/MainTheorem.lean#L130 "TreeProperty.wellFoundedModel_of_vopenka") |
| the transitive set | [`transitiveModel_of_vopenka`](../NoAronszajn/Conclusion/MainTheorem.lean#L150 "TreeProperty.transitiveModel_of_vopenka") |
| the statement for a structure $(M,E)$ | [`noAronszajnTrees_of_vopenka`](../NoAronszajn/Conclusion/MainTheorem.lean#L158 "TreeProperty.noAronszajnTrees_of_vopenka") |

## 10. Historical remarks

The problem is attributed to Foreman and Magidor in the introduction to
[Cummings, Hayut, Magidor, Neeman, Sinapova and Unger](https://arxiv.org/abs/2505.08118).
Their Theorem 1.1 gives the tree property at the regular cardinals in
$[\aleph_2,\aleph_{\omega^2+3}]$, with $\aleph_{\omega^2}$ a strong limit. The same
introduction states the consequence of Specker's theorem used in §1.

The regular successor argument follows the work of Mitchell, Abraham and
[Cummings and Foreman](https://www.sciencedirect.com/science/article/pii/S0001870897916807).
The two uses of an embedding at a singular limit and the use of systems go back to
[Magidor and Shelah](https://arxiv.org/abs/math/9501220). The local preparations use the
[lottery method of Hamkins](https://arxiv.org/abs/math/9808012) and size functions of
Menas. The inverse systems in §3 follow the pattern of Prikry and Magidor. For the use of
complete Boolean algebras as conditions in a different setting see
[Viale](https://arxiv.org/abs/1305.2058).

For the choice of the embedding after the products have been formed, see §3.
The passage from uniform to actual comparison is in §§5 and 7, and the
absorption over an earlier index is in §7. The [bibliography](../formalization.yaml)
gives further references. We make no claim of priority.
