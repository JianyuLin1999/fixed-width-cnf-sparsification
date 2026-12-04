import StandardModel
import BlockOptions
import Mathlib.Tactic

/-! Prefix certificates for unrestricted signed width-three candidate pieces.
Variables of a clause may come from different blocks. -/
namespace Phase9.LocalBarrier
open Finset Phase3.StandardModel Phase3.BlockOptions
open scoped Classical
variable {t : ℕ} {V : Type*} [Fintype V] [DecidableEq V]
abbrev C (t : ℕ) (V : Type*) := Clause (Fin t × V)
abbrev W (t : ℕ) (V : Type*) := Word t (Finset V)
def eval (w : W t V) (v : Fin t × V) : Bool := decide (v.2∉w v.1)
def side (i : Fin t) (c : C t V) (b : Bool) : Finset V :=
  univ.filter (fun v => ((i,v),b)∈c)
def emb (i : Fin t) (e : Finset V) : C t V := e.image (fun v => ((i,v),true))
def scope (c : C t V) : Finset (Fin t) := c.image (fun l => l.1.1)
def active (w : W t V) (π : Order t) (i : Fin t) (c : C t V) : Prop :=
  ∀ l∈c, l.1.1≠i → π l.1.1<π i ∧ eval w l.1≠l.2
noncomputable def source (G : Formula (Fin t × V)) (w : W t V) (π : Order t) (i : Fin t) :=
  G.filter (fun c => active w π i c ∧ (side i c true).card≤2 ∧ Disjoint (side i c true) (side i c false))
noncomputable def keys (G : Formula (Fin t × V)) (w : W t V) (π : Order t) (i : Fin t) :=
  (source G w π i).image (fun c => side i c true)
def avoids (K : Finset (Finset V)) (Z : Finset V) := ∀ P∈K, ¬P⊆Z

theorem side_size (i : Fin t) (c : C t V) (b : Bool) : (side i c b).card ≤ c.card := by
  let f (v : V) := ((i,v),b)
  have inj : Function.Injective f := fun a z eq => congrArg (fun l : (Fin t × V) × Bool => l.1.2) eq
  rw [← card_image_of_injective (side i c b) inj]
  apply card_le_card
  rintro l hl
  obtain ⟨v,hv,rfl⟩ := mem_image.mp hl
  exact (mem_filter.mp hv).2

omit [Fintype V] in
theorem emb_size (i : Fin t) (e : Finset V) : (emb i e).card=e.card :=
  card_image_of_injective _ (fun _ _ eq => congrArg (fun l : (Fin t × V) × Bool => l.1.2) eq)

/-- The formula is evaluated on a private bad local set at the current block.
All other variables retain the accepted word. A missing positive triple has
a rejecting clause with at most two local positive literals. -/
theorem witness (G : Formula (Fin t × V)) (w : W t V) (i : Fin t) (e : Finset V)
    (accepted : models G (eval w)) (reject : ¬models G (eval (Function.update w i e)))
    (wid : ∀ c∈G,c.card≤3) (triple : e.card=3) (missing : emb i e∉G) :
    ∃ c∈G, i∈scope c ∧ (scope c).card≤3 ∧ side i c true⊆e ∧
      (side i c true).card≤2 ∧ Disjoint (side i c true) (side i c false) ∧
      ∀ l∈c,l.1.1≠i → eval w l.1≠l.2 := by
  classical
  obtain ⟨c,hc,no⟩ : ∃ c∈G,¬clauseModels c (eval (Function.update w i e)) := by simpa [models] using reject
  have outside (l) (hl : l∈c) (neq : l.1.1≠i) : eval w l.1≠l.2 := by
    intro eq
    exact no ⟨l,hl,by simpa [eval,Function.update_of_ne neq] using eq⟩
  obtain ⟨l,hl,on⟩ := accepted c hc
  have atI : l.1.1=i := by by_contra nope; exact outside l hl nope on
  have loc : i∈scope c := mem_image.mpr ⟨l,hl,atI⟩
  have pos (v : V) (hv : v∈side i c true) : v∈e := by
    by_contra bad
    exact no ⟨((i,v),true),(mem_filter.mp hv).2,by simp [eval,bad]⟩
  have neg (v : V) (hv : v∈side i c false) : v∉e := by
    intro el
    exact no ⟨((i,v),false),(mem_filter.mp hv).2,by simp [eval,el]⟩
  have small : (side i c true).card≤2 := by
    by_contra! large
    have eq := eq_of_subset_of_card_le (fun v hv => pos v hv) (by omega : e.card≤(side i c true).card)
    have le : emb i e⊆c := by
      intro a ha
      obtain ⟨v,hv,rfl⟩ := mem_image.mp ha
      exact (mem_filter.mp (eq ▸ hv : v∈side i c true)).2
    have eq2 := eq_of_subset_of_card_le le (by simpa [emb_size,triple] using wid c hc)
    exact missing (eq2 ▸ hc)
  exact ⟨c,hc,loc,card_image_le.trans (wid c hc),fun v hv =>pos v hv,small,
    disjoint_left.mpr (fun v hv hn => neg v hn (pos v hv)),outside⟩

/-- Every prefix respecting this certificate induces a forbidden positive subset
of this triple. The forbidden subset itself depends only on the revealed prefix. -/
theorem activate (G : Formula (Fin t × V)) (w : W t V) (π : Order t) (i : Fin t)
    (e : Finset V) (c : C t V) (hc : c∈G) (p : side i c true⊆e)
    (sm : (side i c true).card≤2) (dis : Disjoint (side i c true) (side i c false))
    (off : ∀ l∈c,l.1.1≠i → eval w l.1≠l.2)
    (last : ∀ j∈scope c,π j≤π i) :
    ¬avoids (keys G w π i) e := by
  intro good
  apply good (side i c true) _ p
  refine mem_image.mpr ⟨c,mem_filter.mpr ⟨hc,?_,sm,dis⟩,rfl⟩
  intro l hl ne
  exact ⟨lt_of_le_of_ne (last _ (mem_image.mpr ⟨l,hl,rfl⟩)) (π.injective.ne ne),off l hl ne⟩

/-- Sound upper bound for a local signed restriction. If a proposed block
letter misses the positive shadow, some negative variable of its representative
must be zero, in addition to every variable of the shadow key. -/
theorem repair (G : Formula (Fin t × V)) (w v : W t V) (π : Order t) (i : Fin t)
    (ok : models G (eval v)) (agree : ∀ j,π j<π i → v j=w j)
    (c : C t V) (hc : c∈source G w π i) (fails : side i c true⊆v i) :
    ∃ y∈side i c false,y∈v i ∧ y∉side i c true := by
  obtain ⟨hg,act,_,dis⟩ := mem_filter.mp hc
  obtain ⟨⟨⟨j,y⟩,b⟩,hl,sat⟩ := ok c hg
  by_cases ij : j=i
  · subst j
    cases b
    · refine ⟨y,mem_filter.mpr ⟨mem_univ _,hl⟩,by simpa [eval] using sat,?_⟩
      exact fun yp => disjoint_left.mp dis yp (mem_filter.mpr ⟨mem_univ _,hl⟩)
    · have hy := fails (mem_filter.mpr ⟨mem_univ _,hl⟩ : y∈side i c true)
      simp [eval,hy] at sat
  · obtain ⟨early,off⟩ := act _ hl ij
    exact False.elim (off (by simpa [eval,agree j early] using sat))

/-- Fraction of orders putting i last in a nonempty witness. -/
theorem order_charge (i : Fin t) (T : Finset (Fin t)) (hi : i∈T) :
    Fintype.card (Order t) ≤ T.card*(univ.filter (fun π : Order t => ∀ j∈T, π j≤π i)).card := by
  classical
  let A := univ.filter (fun π : Order t => ∀ j∈T,π j≤π i)
  let m (π : Order t) := (T.exists_max_image π ⟨i,hi⟩).choose
  have spec (π : Order t) := (T.exists_max_image π ⟨i,hi⟩).choose_spec
  let swap (π : Order t) := (Equiv.swap i (m π)).trans π
  have good (π : Order t) : swap π∈A := by
    refine mem_filter.mpr ⟨mem_univ _,fun j hj => ?_⟩
    change π (Equiv.swap i (m π) j) ≤ π (Equiv.swap i (m π) i)
    rw [Equiv.swap_apply_left]
    apply (spec π).2
    by_cases ji : j=i
    · simpa [ji] using (spec π).1
    by_cases jm : j=m π
    · simpa [jm] using hi
    · rwa [Equiv.swap_apply_of_ne_of_ne ji jm]
  let f (π : Order t) : T × A := (⟨m π,(spec π).1⟩,⟨swap π,good π⟩)
  have inj : Function.Injective f := by
    intro π σ eq
    have mEq := congrArg (fun p : T × A => p.1.val) eq
    have sEq := congrArg (fun p : T × A => p.2.val) eq
    change m π=m σ at mEq
    change (Equiv.swap i (m π)).trans π=(Equiv.swap i (m σ)).trans σ at sEq
    rw [←mEq] at sEq
    apply Equiv.ext
    intro j
    have h := DFunLike.congr_fun sEq (Equiv.swap i (m π) j)
    simpa using h
  simpa only [Fintype.card_prod,Fintype.card_coe] using Fintype.card_le_of_injective f inj

end Phase9.LocalBarrier

namespace Phase9.LocalBarrier
open Finset Phase3.StandardModel Phase3.BlockOptions
open scoped Classical
variable {t : ℕ} {V : Type*} [Fintype V] [DecidableEq V]

noncomputable def removed (H : Finset (Finset V)) (G : Formula (Fin t × V))
    (w : W t V) (π : Order t) (i : Fin t) := H.filter (fun e => ¬avoids (keys G w π i) e)

theorem good_orders (H : Finset (Finset V)) (G : Formula (Fin t × V)) (w : W t V) (i : Fin t)
    (ok : models G (eval w)) (rej : ∀ e∈H,¬models G (eval (Function.update w i e)))
    (wid : ∀ c∈G,c.card≤3) (trip : ∀ e∈H,e.card=3)
    (N : ℕ) (npos : 0<N) (bound : H.card≤N) (enough : N≤6*(H.filter (fun e => emb i e∉G)).card) :
    Fintype.card (Order t) ≤ 36*(univ.filter (fun π : Order t => N≤36*(removed H G w π i).card)).card := by
  classical
  let E := H.filter (fun e => emb i e∉G)
  let loss (π : Order t) := (removed H G w π i).card
  let suc (e : Finset V) := (univ.filter (fun π : Order t => ¬avoids (keys G w π i) e)).card
  let O := Fintype.card (Order t)
  have single (e) (hm : e∈E) : O ≤ 3*suc e := by
    obtain ⟨he,missing⟩ := mem_filter.mp hm
    obtain ⟨c,hc,scopei,sw,pe,sm,dis,off⟩ := witness G w i e ok (rej e he) wid (trip e he) missing
    have sub : (univ.filter (fun π : Order t => ∀ j∈scope c,π j≤π i)) ⊆
        univ.filter (fun π : Order t => ¬avoids (keys G w π i) e) := by
      intro π hπ
      exact mem_filter.mpr ⟨mem_univ _,activate G w π i e c hc pe sm dis off (mem_filter.mp hπ).2⟩
    exact (order_charge i (scope c) scopei).trans (Nat.mul_le_mul sw (card_le_card sub))
  have flip : (∑ e∈H,suc e) = ∑ π,loss π := by
    unfold suc loss removed
    simp only [card_eq_sum_ones,sum_filter]
    exact sum_comm
  have agg : E.card*O ≤ 3*∑ π,loss π := by
    calc
      _ = ∑ _e∈E,O := by simp
      _ ≤ ∑ e∈E,3*suc e := sum_le_sum single
      _ = 3*∑ e∈E,suc e := (mul_sum ..).symm
      _ ≤ 3*∑ e∈H,suc e := Nat.mul_le_mul_left _ (sum_le_sum_of_subset (filter_subset ..))
      _ = _ := by rw [flip]
  let good (π : Order t) := N≤36*loss π
  have upper (π : Order t) : 36*loss π ≤ N+36*(if good π then N else 0) := by
    have le : loss π≤N := (card_filter_le ..).trans bound
    by_cases b : good π
    · rw [if_pos b]; omega
    · rw [if_neg b]; dsimp [good] at b; omega
  have whole := sum_le_sum (fun π (_ : π∈(univ : Finset (Order t))) => upper π)
  have count : (∑ π : Order t,if good π then N else 0)=(univ.filter good).card*N := by
    classical
    rw [←Nat.nsmul_eq_mul,←Finset.sum_const,Finset.sum_filter]
  rw [← mul_sum,sum_add_distrib,←mul_sum,count] at whole
  simp only [sum_const,card_univ,Nat.nsmul_eq_mul] at whole
  have bot := Nat.mul_le_mul_right O enough
  have goal : O*N≤(36*(univ.filter good).card)*N := by
    change N*O≤(6*E.card)*O at bot
    change 36*(∑ π,loss π)≤O*N+36*((univ.filter good).card*N) at whole
    nlinarith only [bot,agg,whole]
  exact Nat.le_of_mul_le_mul_right goal npos

omit [Fintype V] [DecidableEq V] in
/-- Unit and empty shadow keys can be encoded by a graph of allowed pairs.
On every word of size at least two and on each triple, avoiding all keys is
exactly the clique condition. -/
theorem pair_graph (K : Finset (Finset V)) (width : ∀ p∈K,p.card≤2)
    (Z : Finset V) (big : 2≤Z.card) :
    avoids K Z ↔ ∀ q∈Z.powersetCard 2,avoids K q := by
  constructor
  · exact fun ok _ h p hp sub => ok p hp (sub.trans (mem_powersetCard.mp h).1)
  · intro incl p hp sub
    obtain ⟨q,pq,qz,qn⟩ := exists_subsuperset_card_eq sub (width p hp) big
    exact incl q (mem_powersetCard.mpr ⟨qz,qn⟩) p hp pq

def level (s : ℕ) : Finset (Finset V) := univ.powersetCard s
def flower (s : ℕ) (P : Finset V) (y : V) := (level s).filter ((insert y P) ⊆ ·)
theorem flower_count (s : ℕ) (P : Finset V) (y : V) (fresh : y∉P) (le : P.card+1≤s) :
    (flower s P y).card=(Fintype.card V-(P.card+1)).choose (s-(P.card+1)) := by
  have eq := card_filter_powersetCard_subset (insert y P) (univ : Finset V) s (subset_univ _)
    (by simpa [card_insert_of_notMem fresh] using le)
  simpa [flower,level,card_insert_of_notMem fresh] using eq

def risk (h s : ℕ) (p : ℕ) := 3*(h-(p+1)).choose (s-(p+1))
def riskTotal (h s : ℕ) := ∑ p∈range 3,h.choose p * risk h s p

omit [DecidableEq V] in
private theorem all_keys_bound (K : Finset (Finset V)) (s : ℕ) (wid : ∀ P∈K,P.card≤2) :
    (∑ P∈K,risk (Fintype.card V) s P.card)≤riskTotal (Fintype.card V) s := by
  classical
  let f := risk (Fintype.card V) s
  have split : (∑ P∈K,f P.card)= ∑ j∈range 3,(K.filter (fun P=>P.card=j)).card*f j := by
    rw [←sum_fiberwise_of_maps_to (g:=Finset.card) (t:=range 3)
      (fun P hP=>mem_range.mpr (show P.card<3 from by have := wid P hP; omega)) (fun P=>f P.card)]
    apply sum_congr rfl
    intro j _
    calc
      _ = ∑ _P ∈ K.filter (fun P=>P.card=j),f j := sum_congr rfl fun P hP => congrArg f (mem_filter.mp hP).2
      _ = _ := by simp
  change (∑ P∈K,f P.card)≤_
  rw [split]
  apply sum_le_sum
  intro j _
  have sub : K.filter (fun P=>P.card=j) ⊆ (univ : Finset V).powersetCard j := by
    intro P hp
    exact mem_powersetCard.mpr ⟨subset_univ _,(mem_filter.mp hp).2⟩
  apply Nat.mul_le_mul_right _ (by simpa using card_le_card sub)

theorem options_count (G : Formula (Fin t × V)) (w : W t V) (π : Order t) (i : Fin t)
    (S : Finset (W t V)) (R : Finset (Finset V)) (s : ℕ) (ss : 3≤s)
    (rs : ∀ v∈S,∀ j,v j∈R) (lay : ∀ Z∈R,Z.card=s) (ok : ∀ v∈S,models G (eval v))
    (wid : ∀ c∈G,c.card≤3) :
    (options S w π i).card ≤ (R.filter (avoids (keys G w π i))).card+riskTotal (Fintype.card V) s := by
  classical
  let K := keys G w π i
  have get (P : ↥K) : ∃ c∈source G w π i,side i c true=P.val := mem_image.mp P.property
  choose rep memRep posEq using get
  let N (P : Finset V) := if hp : P∈K then side i (rep ⟨P,hp⟩) false else ∅
  let exceptions (P : Finset V) := (N P).biUnion (flower s P)
  have keyWid (P) (hp : P∈K) : P.card≤2 := by
    have h := (mem_filter.mp (memRep ⟨P,hp⟩)).2.2.1
    simpa only [posEq] using h
  have contain : options S w π i ⊆ (R.filter (avoids K)) ∪ K.biUnion exceptions := by
    intro Z hz
    obtain ⟨v,hv,vi,agree⟩ : ∃ v∈S, v i=Z ∧ ∀ j,π j<π i → v j=w j := by simpa [options] using hz
    have ri : Z∈R := vi ▸ rs v hv i
    by_cases av : avoids K Z
    · exact mem_union_left _ (mem_filter.mpr ⟨ri,av⟩)
    · obtain ⟨P,hp,fails⟩ : ∃ P∈K,P⊆Z := by simpa [avoids] using av
      obtain ⟨y,yn,yz,_⟩ := repair G w v π i (ok v hv) agree (rep ⟨P,hp⟩) (memRep _) (by simpa [posEq,vi] using fails)
      refine mem_union_right _ (mem_biUnion.mpr ⟨P,hp,mem_biUnion.mpr ⟨y,?_,?_⟩⟩)
      · simpa [N,hp] using yn
      · exact mem_filter.mpr ⟨mem_powersetCard.mpr ⟨subset_univ _,lay Z ri⟩,insert_subset (vi ▸ yz) fails⟩
  have bound (P) (hp : P∈K) : (exceptions P).card≤risk (Fintype.card V) s P.card := by
    have small := keyWid P hp
    let c := rep ⟨P,hp⟩
    have ms := mem_filter.mp (memRep ⟨P,hp⟩)
    have negs : (N P).card ≤ 3 := by simpa [N,hp,c] using (side_size i c false).trans (wid c ms.1)
    have one (y) (hy : y∈N P) : (flower s P y).card=(Fintype.card V-(P.card+1)).choose (s-(P.card+1)) := by
      apply flower_count
      · have hn : y∈side i c false := by simpa [N,hp,c] using hy
        intro py
        apply disjoint_left.mp ms.2.2.2 _ hn
        simpa [posEq,c] using py
      · omega
    calc
      _ ≤ ∑ y∈N P,(flower s P y).card := card_biUnion_le
      _ = ∑ _y∈N P,(Fintype.card V-(P.card+1)).choose (s-(P.card+1)) := sum_congr rfl one
      _ ≤ _ := by simp only [sum_const,Nat.nsmul_eq_mul,risk]; exact Nat.mul_le_mul_right _ negs
  exact (card_le_card contain).trans ((card_union_le ..).trans (Nat.add_le_add_left
    (card_biUnion_le.trans ((sum_le_sum bound).trans (all_keys_bound K s keyWid))) _))
end Phase9.LocalBarrier

namespace Phase9.LocalBarrier
open Finset Phase3.StandardModel Phase3.BlockOptions
open scoped Classical
variable {t : ℕ} {V : Type*} [Fintype V] [DecidableEq V]
def survives (K : Finset (Finset V)) (N : Finset V → Finset V) (Z : Finset V) :=
  ∀ P∈K,P⊆Z → ∃ u∈N P,u∈Z

theorem representative_options (G : Formula (Fin t × V)) (w : W t V) (π : Order t) (i : Fin t)
    (S : Finset (W t V)) (R : Finset (Finset V)) (rs : ∀ v∈S,∀ j,v j∈R)
    (ok : ∀ v∈S,models G (eval v)) (wid : ∀ c∈G,c.card≤3) :
    ∃ N : Finset V → Finset V,
      (∀ P∈keys G w π i,P.card≤2 ∧ (N P).card≤3 ∧ Disjoint P (N P)) ∧
      options S w π i ⊆ R.filter (survives (keys G w π i) N) := by
  classical
  let K := keys G w π i
  have get (P : ↥K) : ∃ c∈source G w π i,side i c true=P.val := mem_image.mp P.property
  choose rep hc eq using get
  let N (P : Finset V) := if h : P∈K then side i (rep ⟨P,h⟩) false else ∅
  refine ⟨N,?_,?_⟩
  · intro P hp
    change P∈K at hp
    have hw := mem_filter.mp (hc ⟨P,hp⟩)
    simpa only [N,dif_pos hp,eq] using
      And.intro hw.2.2.1 (And.intro ((side_size i _ false).trans (wid _ hw.1)) hw.2.2.2)
  · intro Z hZ
    obtain ⟨v,hv,vi,agree⟩ : ∃ v∈S,v i=Z ∧ ∀ j,π j<π i → v j=w j := by simpa [options] using hZ
    refine mem_filter.mpr ⟨vi ▸ rs v hv i,?_⟩
    intro P hp bad
    change P∈K at hp
    obtain ⟨u,un,uz,_⟩ := repair G w v π i (ok v hv) agree (rep ⟨P,hp⟩) (hc _)
      (by simpa only [eq,vi] using bad)
    exact ⟨u,by simpa [N,hp] using un,vi ▸ uz⟩

theorem uniform_test (K : Finset (Finset V)) (N : Finset V → Finset V) (s : ℕ) (hs : 3≤s)
    (bounds : ∀ P∈K,P.card≤2 ∧ (N P).card≤3 ∧ Disjoint P (N P)) :
    ((level s).filter (survives K N)).card ≤ ((level s).filter (avoids K)).card+riskTotal (Fintype.card V) s := by
  classical
  let X (P : Finset V) := (N P).biUnion (flower s P)
  have sub : (level s).filter (survives K N) ⊆ (level s).filter (avoids K) ∪ K.biUnion X := by
    intro Z hZ
    obtain ⟨hl,good⟩ := mem_filter.mp hZ
    by_cases av : avoids K Z
    · exact mem_union_left _ (mem_filter.mpr ⟨hl,av⟩)
    · obtain ⟨P,hp,bad⟩ : ∃ P∈K,P⊆Z := by simpa [avoids] using av
      obtain ⟨u,un,uz⟩ := good P hp bad
      exact mem_union_right _ (mem_biUnion.mpr ⟨P,hp,mem_biUnion.mpr
        ⟨u,un,mem_filter.mpr ⟨hl,insert_subset uz bad⟩⟩⟩)
  have localBound (P) (hp : P∈K) : (X P).card ≤ risk (Fintype.card V) s P.card := by
    obtain ⟨p2,n3,dis⟩ := bounds P hp
    have one (u) (hu : u∈N P) := flower_count s P u (fun h=> disjoint_left.mp dis h hu) (by omega)
    calc
      _ ≤ ∑ u∈N P,(flower s P u).card := card_biUnion_le
      _ = ∑ _u∈N P,(Fintype.card V-(P.card+1)).choose (s-(P.card+1)) := sum_congr rfl one
      _ ≤ _ := by simp only [sum_const,Nat.nsmul_eq_mul,risk];exact Nat.mul_le_mul_right _ n3
  exact (card_le_card sub).trans ((card_union_le ..).trans (Nat.add_le_add_left (card_biUnion_le.trans
    ((sum_le_sum localBound).trans (all_keys_bound K s fun P hp => (bounds P hp).1))) _))
end Phase9.LocalBarrier

namespace Phase9.LocalBarrier
open Finset
theorem risk_identity (h s p : ℕ) (ph : p+1≤s) (sh : s≤h) :
    (h-p) * (h.choose p * (h-(p+1)).choose (s-(p+1))) =
       (h.choose s)*(s.choose p)*(s-p) := by
  have ep := Nat.add_one_mul_choose_eq (h-(p+1)) (s-(p+1))
  have eh : h-(p+1)+1=h-p := by omega
  have es : s-(p+1)+1=s-p := by omega
  rw [eh,es] at ep
  have mixed := Nat.choose_mul (n:=h) (k:=s) (s:=p) (by omega)
  calc
    _ = h.choose p*((h-p)*(h-(p+1)).choose (s-(p+1))) := by ring
    _ = _ := by rw [ep,mixed];ring
/-- The layer repair term arising from a signed representative is at most
9 s^3/(h−2) of the full s-layer (natural-number form, no division). -/
theorem risk_bound (h s : ℕ) (ss : 3≤s) (sh : s≤h) :
    (h-2)*riskTotal h s ≤ 9*s^3*h.choose s := by
  have each (p : ℕ) (hp : p∈range 3) : (h-2)*(h.choose p * risk h s p) ≤ 3*s^3*h.choose s := by
    have pp := mem_range.mp hp
    have ep := risk_identity h s p (by omega) sh
    have small : s.choose p≤s^2 := by
      interval_cases p
      · rw [Nat.choose_zero_right]; nlinarith
      · simp; nlinarith
      · have z := Nat.choose_mul (n:=s) (k:=2) (s:=1) (by decide)
        simp at z
        nlinarith only [z,Nat.sub_le s 1,ss,Nat.mul_le_mul_left s (Nat.sub_le s 1)]
    have up := Nat.mul_le_mul small (Nat.sub_le s p)
    calc
      (h-2)*(h.choose p * risk h s p) ≤ (h-p)*(h.choose p * risk h s p) := Nat.mul_le_mul_right _ (by omega)
      _ = 3*((h-p)*(h.choose p*(h-(p+1)).choose (s-(p+1)))) := by unfold risk;ring
      _ = 3*((h.choose s)*(s.choose p)*(s-p)) := by rw [ep]
      _ ≤ 3*s^3*h.choose s := by nlinarith only [Nat.mul_le_mul_left (3*h.choose s) up]
  unfold riskTotal
  rw [mul_sum]
  calc
    _ ≤ ∑ _p∈range 3,3*s^3*h.choose s := sum_le_sum each
    _ = _ := by simp;ring
end Phase9.LocalBarrier
