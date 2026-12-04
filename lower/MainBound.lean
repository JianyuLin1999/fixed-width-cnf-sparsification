import LocalBarrier
import LocalUpper
import CapEntropy

/-! Finite conditional bound for every actual signed candidate, including
clauses meeting several blocks. The local sampling property is explicit. -/
namespace Phase9.MainBound
open Finset Phase3.StandardModel Phase3.BlockOptions Phase9.LocalBarrier
open scoped Classical
variable {t : ℕ} {V : Type*} [Fintype V] [DecidableEq V]
def input (t : ℕ) (H : Finset (Finset V)) : Formula (Fin t × V) :=
  univ.biUnion (fun i => H.image (emb i))
noncomputable def accepted (G : Formula (Fin t × V)) (R : Finset (Finset V)) :
    Finset (W t V) := (Fintype.piFinset (fun _ : Fin t => R)).filter (fun w => models G (eval w))
omit [Fintype V] [DecidableEq V] in
theorem residual_size (t : ℕ) (R : Finset (Finset V)) :
    (Fintype.piFinset (fun _ : Fin t => R)).card=R.card^t := by simp

omit [Fintype V] in
theorem input_spec (H : Finset (Finset V)) (w : W t V) :
    models (input t H) (eval w) ↔ ∀ i,∀ e∈H,¬e⊆w i := by
  classical
  constructor
  · intro ok i e he sub
    have use := ok (emb i e) (mem_biUnion.mpr ⟨i,mem_univ _,mem_image_of_mem _ he⟩)
    obtain ⟨l,hl,hit⟩ := use
    obtain ⟨v,hv,rfl⟩ := mem_image.mp hl
    simp [eval,sub hv] at hit
  · intro safe c hc
    obtain ⟨i,_,e,he,rfl⟩ := (by simpa [input,Finset.mem_image] using hc :
      ∃ i∈(univ : Finset (Fin t)),∃ e∈H,emb i e=c)
    obtain ⟨v,ev,zv⟩ := not_subset.mp (safe i e he)
    exact ⟨((i,v),true),mem_image_of_mem _ ev,by simp [eval,zv]⟩

def unkept (H : Finset (Finset V)) (G : Formula (Fin t × V)) (i : Fin t) :=
  H.filter (fun e => emb i e∉G)
omit [Fintype V] in
private theorem embedding_inj (i : Fin t) : Function.Injective (emb (V:=V) i) := by
  intro x y eq
  ext v
  have h := Finset.ext_iff.mp eq ((i,v),true)
  simpa [emb] using h

omit [Fintype V] in
theorem charge (H : Finset (Finset V)) (G : Formula (Fin t × V)) (non : ∀ e∈H,e.Nonempty) :
    t*H.card ≤ G.card + ∑ i, (unkept H G i).card := by
  classical
  let kept (i : Fin t) := H.filter (fun e => emb i e∈G)
  let cs (i : Fin t) := (kept i).image (emb i)
  have size (i : Fin t) : (cs i).card = (kept i).card := card_image_of_injective _ (embedding_inj _)
  have dis (i j : Fin t) (ne : i≠j) : Disjoint (cs i) (cs j) := by
    apply disjoint_left.mpr
    intro c hi hj
    obtain ⟨e,he,ie⟩ := mem_image.mp hi
    obtain ⟨f,_,jf⟩ := mem_image.mp hj
    obtain ⟨x,hx⟩ := non _ (mem_filter.mp he).1
    have h : ((i,x),true)∈emb j f := by rw [jf,←ie]; exact mem_image_of_mem _ hx
    obtain ⟨y,_,eq⟩ := mem_image.mp h
    exact ne (congrArg (fun l : (Fin t × V) × Bool => l.1.1) eq).symm
  have under : univ.biUnion cs ⊆ G := by
    intro c hc
    obtain ⟨i,_,m⟩ := mem_biUnion.mp hc
    obtain ⟨e,he,rfl⟩ := mem_image.mp m
    exact (mem_filter.mp he).2
  have kc : (∑ i,(kept i).card)≤G.card := by
    simp_rw [←size]
    rw [←card_biUnion (fun i _ j _ ij => dis i j ij)]
    exact card_le_card under
  have split (i) : (kept i).card+(unkept H G i).card=H.card := card_filter_add_card_filter_not ..
  have net := sum_congr (s₁:=univ) rfl (fun i _ => split i)
  simp only [sum_add_distrib,sum_const,card_univ,Fintype.card_fin,Nat.nsmul_eq_mul] at net
  omega

/-- The tested class depends only on the single block, residual and fraction.
Rows need not include every independent set of the base input. -/
def Sample (R : Finset (Finset V)) (β : ℝ) : Prop :=
  ∀ (K : Finset (Finset V)) (N : Finset V → Finset V),
    (∀ P∈K,P.card≤2 ∧ (N P).card≤3 ∧ Disjoint P (N P)) →
    (level (V:=V) 3).card ≤ 24*((level 3).filter (fun e => ¬avoids K e)).card →
    ((R.filter (survives K N)).card:ℝ) ≤ β*R.card

theorem full_bound (H R : Finset (Finset V)) (G : Formula (Fin t × V))
    (trip : ∀ e∈H,e.card=3) (non : R.Nonempty) (nn : 0<(level (V:=V) 3).card)
    (dense : (level (V:=V) 3).card≤2*H.card)
    (budget : 4*G.card≤t*(level (V:=V) 3).card)
    (wid : ∀ c∈G,c.card≤3) (sound : ∀ z,models G z → models (input t H) z)
    (β : ℝ) (bp : 0<β) (b1 : β≤1) (sample : Sample R β) :
    ((accepted G R).card:ℝ) ≤ (R.card:ℝ)^t*β^((t:ℝ)/24) := by
  classical
  let S := accepted G R
  let raw := (level (V:=V) 3).card
  let basis := unkept H G
  let blocked (w : W t V) (π : Order t) (i : Fin t) :=
    (level (V:=V) 3).filter (fun e => ¬avoids (keys G w π i) e)
  let cnt (w : W t V) (π : Order t) (i : Fin t) := (blocked w π i).card
  let hot (π : Order t) (w : W t V) := Local9.Activation.hot raw 24 (cnt w) π
  have rs (w : W t V) (hw : w∈S) (i : Fin t) : w i∈R := (Fintype.mem_piFinset.mp (mem_filter.mp hw).1) _
  have ok (w : W t V) (hw : w∈S) : models G (eval w) := (mem_filter.mp hw).2
  have reject (w : W t V) (i : Fin t) (e : Finset V) (he : e∈H) :
      ¬models G (eval (Function.update w i e)) := by
    intro g
    have bad := (input_spec H _).mp (sound _ g) i e he
    exact bad (by simp)
  have sv := charge H G (fun e he => card_pos.mp (by rw [trip e he]; decide))
  have td := Nat.mul_le_mul_left t dense
  have enough : t*raw ≤ 4*∑ i,(basis i).card := by
    change t*(level (V:=V) 3).card≤4*∑ i,(unkept H G i).card
    nlinarith only [sv,budget,td]
  have count (w : W t V) (hw : w∈S) :
      Fintype.card (Order t)*t≤24*∑ π,(hot π w).card := by
    have activate_sum := Local9.Activation.activation_sum basis (blocked w) 3 (by
      intro i e he
      obtain ⟨eh,miss⟩ := mem_filter.mp he
      obtain ⟨c,hc,hi,sc,pe,small,disjoint,off⟩ :=
        witness G w i e (ok w hw) (reject w i e eh) wid (trip e eh) miss
      refine ⟨scope c,hi,sc,?_⟩
      intro π last
      exact mem_filter.mpr ⟨mem_powersetCard.mpr ⟨subset_univ _,trip e eh⟩,
        activate G w π i e c hc pe small disjoint off last⟩)
    exact Local9.Activation.hot_orders (cnt w) raw 3 4 _ nn
      (fun _ _ => card_le_card (filter_subset ..)) enough activate_sum
  have cap (π : Order t) (w : W t V) (_ : w∈S) (i : Fin t) : ((options S w π i).card:ℝ) ≤ R.card := by
    exact_mod_cast card_le_card (show options S w π i ⊆ R from fun _ hz => by
      obtain ⟨v,hv,vi,_⟩ : ∃ v∈S, v i=_ ∧ ∀ j,π j<π i → v j=w j := by simpa [options] using hz
      exact vi ▸ rs v hv i)
  have localBound (π : Order t) (w : W t V) (_ : w∈S) (i : Fin t) (hi : i∈hot π w) :
      ((options S w π i).card:ℝ) ≤ β*R.card := by
    obtain ⟨N,valid,bnd⟩ := representative_options G w π i S R rs ok wid
    exact (show ((options S w π i).card:ℝ)≤((R.filter (survives (keys G w π i) N)).card:ℝ) by
      exact_mod_cast card_le_card bnd).trans (sample _ N valid (mem_filter.mp hi).2)
  have mean : (Fintype.card (Order t):ℝ)*(S.card:ℝ)*((t:ℝ)/24) ≤ ∑ π,∑ w∈S,((hot π w).card:ℝ) := by
    have sum := sum_le_sum count
    rw [sum_const] at sum
    simp only [Nat.nsmul_eq_mul,←mul_sum] at sum
    rw [sum_comm] at sum
    have cast : (S.card:ℝ)*((Fintype.card (Order t):ℝ)*t) ≤ 24*∑ π,∑ w∈S,((hot π w).card:ℝ) := by exact_mod_cast sum
    linarith only [cast]
  exact Phase9.LogPrefix.count_cap S hot R.card β ((t:ℝ)/24) (by exact_mod_cast card_pos.mpr non)
    bp b1 cap localBound mean

end Phase9.MainBound

namespace Phase9.MainBound
open Finset Phase3.StandardModel Phase3.BlockOptions Phase9.LocalBarrier
open scoped Classical
variable {t : ℕ} {V : Type*} [Fintype V] [DecidableEq V]

/-- A residual consisting of legal local zero sets is a genuine set of input
solutions. An exact OR cover by budgeted pieces must spend at least the
reciprocal of the one-piece fraction. -/
theorem cover_size {I : Type*} [Fintype I] (H R : Finset (Finset V))
    (Gs : I → Formula (Fin t × V))
    (trip : ∀ e∈H,e.card=3) (non : R.Nonempty) (nn : 0<(level (V:=V) 3).card)
    (dense : (level (V:=V) 3).card≤2*H.card)
    (res : ∀ Z∈R,∀ e∈H,¬e⊆Z)
    (budget : ∀ a,4*(Gs a).card≤t*(level (V:=V) 3).card)
    (wid : ∀ a,∀ c∈Gs a,c.card≤3)
    (cover : ∀ z,models (input t H) z ↔ ∃ a,models (Gs a) z)
    (β : ℝ) (bp : 0<β) (b1 : β≤1) (sample : Sample R β) :
    1≤(Fintype.card I:ℝ)*β^((t:ℝ)/24) := by
  classical
  let pool := Fintype.piFinset (fun _ : Fin t => R)
  have inside : pool ⊆ univ.biUnion (fun a => accepted (Gs a) R) := by
    intro w hw
    have ok : models (input t H) (eval w) := (input_spec H _).2
      (fun i e he => res (w i) ((Fintype.mem_piFinset.mp hw) i) e he)
    obtain ⟨a,ha⟩ := (cover _).mp ok
    exact mem_biUnion.mpr ⟨a, mem_univ _, mem_filter.mpr ⟨hw,ha⟩⟩
  have allN := (card_le_card inside).trans card_biUnion_le
  rw [show pool.card=R.card^t from residual_size t R] at allN
  have allR : (R.card:ℝ)^t ≤ ∑ a : I,((accepted (Gs a) R).card:ℝ) := by exact_mod_cast allN
  have part (a : I) := full_bound H R (Gs a) trip non nn dense (budget a) (wid a)
    (fun z hz => (cover z).2 ⟨a,hz⟩) β bp b1 sample
  have upper := allR.trans (sum_le_sum (fun a _ => part a))
  simp only [sum_const,card_univ,nsmul_eq_mul] at upper
  have rp : (0:ℝ)<R.card := by exact_mod_cast card_pos.mpr non
  apply le_of_mul_le_mul_left (a := (R.card:ℝ)^t) _ (pow_pos rp t)
  simpa only [mul_one,mul_left_comm,mul_assoc] using upper
end Phase9.MainBound
