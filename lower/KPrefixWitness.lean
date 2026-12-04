import MainBound

/-! Actual signed CNF witnesses for arbitrary fixed width. -/
namespace ExactWidth.Prefix
open Finset Phase3.StandardModel Phase3.BlockOptions
open Phase9.LocalBarrier
open scoped Classical
variable {t : ℕ} {V : Type*} [Fintype V] [DecidableEq V]
noncomputable def kSource (k : ℕ) (G : Formula (Fin t × V)) (w : W t V) (π : Order t) (i : Fin t) :=
  G.filter (fun c => active w π i c ∧ (side i c true).card≤k-1 ∧ Disjoint (side i c true) (side i c false))
noncomputable def kKeys (k : ℕ) (G : Formula (Fin t × V)) (w : W t V) (π : Order t) (i : Fin t) :=
  (kSource k G w π i).image (fun c => side i c true)
theorem kwitness (k : ℕ) (G : Formula (Fin t × V)) (w : W t V) (i : Fin t) (e : Finset V)
    (accepted : models G (eval w)) (reject : ¬models G (eval (Function.update w i e)))
    (wid : ∀ c∈G,c.card≤k) (triple : e.card=k) (missing : emb i e∉G) :
    ∃ c∈G, i∈scope c ∧ (scope c).card≤k ∧ side i c true⊆e ∧
      (side i c true).card≤k-1 ∧ Disjoint (side i c true) (side i c false) ∧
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
  have small : (side i c true).card≤k-1 := by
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
of this edge. The forbidden subset itself depends only on the revealed prefix. -/
theorem kactivate (k : ℕ) (G : Formula (Fin t × V)) (w : W t V) (π : Order t) (i : Fin t)
    (e : Finset V) (c : C t V) (hc : c∈G) (p : side i c true⊆e)
    (sm : (side i c true).card≤k-1) (dis : Disjoint (side i c true) (side i c false))
    (off : ∀ l∈c,l.1.1≠i → eval w l.1≠l.2)
    (last : ∀ j∈scope c,π j≤π i) :
    ¬avoids (kKeys k G w π i) e := by
  intro good
  apply good (side i c true) _ p
  refine mem_image.mpr ⟨c,mem_filter.mpr ⟨hc,?_,sm,dis⟩,rfl⟩
  intro l hl ne
  exact ⟨lt_of_le_of_ne (last _ (mem_image.mpr ⟨l,hl,rfl⟩)) (π.injective.ne ne),off l hl ne⟩

/-- Sound upper bound for a local signed restriction. If a proposed block
letter misses the positive shadow, some negative variable of its representative
must be zero, in addition to every variable of the shadow key. -/
theorem krepair (k : ℕ) (G : Formula (Fin t × V)) (w v : W t V) (π : Order t) (i : Fin t)
    (ok : models G (eval v)) (agree : ∀ j,π j<π i → v j=w j)
    (c : C t V) (hc : c∈kSource k G w π i) (fails : side i c true⊆v i) :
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

theorem krepresentative_options (k : ℕ) (G : Formula (Fin t × V)) (w : W t V) (π : Order t) (i : Fin t)
    (S : Finset (W t V)) (R : Finset (Finset V)) (rs : ∀ v∈S,∀ j,v j∈R)
    (ok : ∀ v∈S,models G (eval v)) (wid : ∀ c∈G,c.card≤k) :
    ∃ N : Finset V → Finset V,
      (∀ P∈kKeys k G w π i,P.card≤k-1 ∧ (N P).card≤k ∧ Disjoint P (N P)) ∧
      options S w π i ⊆ R.filter (survives (kKeys k G w π i) N) := by
  classical
  let K := kKeys k G w π i
  have get (P : ↥K) : ∃ c∈kSource k G w π i,side i c true=P.val := mem_image.mp P.property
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
    obtain ⟨u,un,uz,_⟩ := krepair k G w v π i (ok v hv) agree (rep ⟨P,hp⟩) (hc _)
      (by simpa only [eq,vi] using bad)
    exact ⟨u,by simpa [N,hp] using un,vi ▸ uz⟩

end ExactWidth.Prefix
