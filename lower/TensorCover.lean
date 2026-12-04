import StandardModel
import PrefixWords
import OrderCertificates

/-! A finite one-block certificate valid against *all* signed cross-block CNFs.
The budget is distributed after fixing an accepted word. -/
namespace Phase9.TensorCover
open Finset Phase3.StandardModel Phase3.BlockOptions Phase3.OrderCertificates
open scoped Classical
variable {V A : Type*} [DecidableEq V] [DecidableEq A] [Fintype A] {t : ℕ}
abbrev Global (t : ℕ) (V : Type*) := Formula (Fin t × V)
def val (decode : A → V → Bool) (w : Word t A) (v : Fin t × V) := decode (w v.1) v.2
noncomputable def words (G : Global t V) (d : A → V → Bool) : Finset (Word t A) :=
  univ.filter (fun w => models G (val d w))
noncomputable def live (G : Global t V) (u : Fin t × V → Bool) (i : Fin t) :=
  G.filter (fun c => ∀ l∈c, u l.1=l.2 → l.1.1=i)
def cut (c : Clause (Fin t × V)) (i : Fin t) : Clause V :=
  (c.filter (fun l => l.1.1=i)).image (fun l => (l.1.2,l.2))
noncomputable def sliced (G : Global t V) (u : Fin t × V → Bool) (i : Fin t) :=
  (live G u i).image (fun c => cut c i)
def plug (u : Fin t × V → Bool) (i : Fin t) (s : V → Bool) (v : Fin t × V) :=
  if v.1=i then s v.2 else u v

theorem slice_spec (G : Global t V) (u : Fin t × V → Bool) (i : Fin t) (s : V → Bool) :
    models (sliced G u i) s ↔ models G (plug u i s) := by
  constructor
  · intro h c hc
    by_cases hc' : c ∈ live G u i
    · obtain ⟨l,hl,lit⟩ := h _ (mem_image_of_mem _ hc')
      obtain ⟨p,hp,rfl⟩ := mem_image.mp hl
      exact ⟨p,(mem_filter.mp hp).1,by simpa [plug,(mem_filter.mp hp).2] using lit⟩
    · have hn : ¬∀ l∈c,u l.1=l.2 → l.1.1=i := by
        intro ok; exact hc' (mem_filter.mpr ⟨hc,ok⟩)
      push Not at hn
      obtain ⟨l,hl,yes,off⟩ := hn
      exact ⟨l,hl,by simpa [plug,off] using yes⟩
  · intro H c hc
    obtain ⟨b,hb,rfl⟩ := mem_image.mp hc
    obtain ⟨l,hl,yes⟩ := H _ (mem_filter.mp hb).1
    have loc : l.1.1=i := by
      by_contra hh
      exact hh ((mem_filter.mp hb).2 l hl (by simpa [plug,hh] using yes))
    exact ⟨(l.1.2,l.2),mem_image.mpr ⟨l,mem_filter.mpr ⟨hl,loc⟩,rfl⟩,by simpa [plug,loc] using yes⟩

theorem slice_width (G : Global t V) (u : Fin t × V → Bool) (i : Fin t)
    {k : ℕ} (wid : ∀ c∈G,c.card≤k) : ∀ c∈sliced G u i,c.card≤k := by
  intro c hc
  obtain ⟨b,hb,rfl⟩ := mem_image.mp hc
  exact card_image_le.trans ((card_filter_le ..).trans (wid b (mem_filter.mp hb).1))

theorem exact_charge (G : Global t V) (u : Fin t × V → Bool) (ok : models G u) :
    ∑ i,(sliced G u i).card ≤ G.card := by
  classical
  have pair : (↑(univ : Finset (Fin t)) : Set (Fin t)).PairwiseDisjoint (live G u) := by
    intro i _ j _ neq
    apply Finset.disjoint_left.mpr
    intro c ha hb
    obtain ⟨l,hl,truth⟩ := ok _ (mem_filter.mp ha).1
    exact neq (((mem_filter.mp ha).2 l hl truth).symm.trans ((mem_filter.mp hb).2 l hl truth))
  calc
    _ ≤ ∑ i,(live G u i).card := sum_le_sum fun _ _ => card_image_le
    _ = (univ.biUnion (live G u)).card := (card_biUnion pair).symm
    _ ≤ _ := card_le_card (by intro c hc; obtain ⟨i,_,hi⟩ := mem_biUnion.mp hc; exact (mem_filter.mp hi).1)

omit [DecidableEq V] [DecidableEq A] in
theorem certificates (G : Global t V) (d : A → V → Bool) (w : Word t A) (hw : w∈words G d)
    {k : ℕ} (wid : ∀ c∈G,c.card≤k) (i : Fin t) (a : A) (ha : a∈denied (words G d) w i) :
    ∃ T, T.card≤k ∧ BlocksExtension (words G d) w i a T := by
  classical
  have bad : ¬ models G (val d (Function.update w i a)) := by simpa [denied,words] using ha
  obtain ⟨c,hc,miss⟩ := not_forall₂.mp bad
  let T := c.image (fun l => l.1.1)
  refine ⟨T,card_image_le.trans (wid c hc),?_,?_⟩
  · obtain ⟨l,hl,hv⟩ := (mem_filter.mp hw).2 c hc
    by_contra no
    have hi : l.1.1≠i := by intro eq; exact no (mem_image.mpr ⟨l,hl,eq⟩)
    exact miss ⟨l,hl,by simpa [val,Function.update_of_ne hi] using hv⟩
  · intro v hv hvi agree
    obtain ⟨l,hl,yes⟩ := (mem_filter.mp hv).2 c hc
    have ht : l.1.1∈T := mem_image_of_mem _ hl
    have eq : Function.update w i a l.1.1 = v l.1.1 := by
      by_cases H : l.1.1=i
      · simp [H,hvi]
      · simp [Function.update_of_ne H,agree _ ht H]
    exact miss ⟨l,hl,by simpa only [val,eq] using yes⟩

theorem missing (G : Global t V) (d : A → V → Bool) (w : Word t A) (i : Fin t) :
    (denied (words G d) w i).card+(univ.filter (fun a => models (sliced G (val d w) i) (d a))).card=Fintype.card A := by
  classical
  have update (a : A) : plug (val d w) i (d a)=val d (Function.update w i a) := by
    funext v
    by_cases h : v.1=i <;> simp [plug,val,h,Function.update_of_ne]
  have eq : denied (words G d) w i = (univ.filter (fun a => models (sliced G (val d w) i) (d a)))ᶜ := by
    ext a; simp [denied,words,slice_spec,update]
  rw [eq,Finset.card_compl]; have := card_le_univ (univ.filter (fun a => models (sliced G (val d w) i) (d a)))
  omega

/-- A nonnegative-slope affine upper bound for the absolute number of labels
captured locally. Hypotheses concern only one copy of the input. -/
theorem tensor [Nonempty A] (F : Formula V) (d : A → V → Bool) (G : Global t V)
    {k : ℕ} (hk : 0<k) (wid : ∀ c∈G,c.card≤k)
    (sound : ∀ u,models G u → ∀ i, models F (fun v => u (i,v)))
    (a b B : ℝ) (hb : 0≤b)
    (block : ∀ H : Formula V, (∀ c∈H,c.card≤k) → (∀ s,models H s → models F s) →
      ((univ.filter (fun z => models H (d z))).card:ℝ) ≤ a+b*(H.card:ℝ))
    (cost : (G.card:ℝ)≤(t:ℝ)*B)
    (pos : 0 < (Fintype.card A:ℝ)-((Fintype.card A:ℝ)-(a+b*B))/k) :
    ((words G d).card:ℝ) ≤ ((Fintype.card A:ℝ)-((Fintype.card A:ℝ)-(a+b*B))/k)^t := by
  classical
  apply Phase3.PrefixWords.count_of_total_options _ _ pos
  intro w hw
  let S := words G d
  let U := val d w
  let q : ℝ := Fintype.card A
  let m : Fin t → ℝ := fun i => (denied S w i).card
  let o : ℝ := Fintype.card (Order t)
  have H (i : Fin t) : q ≤ m i + (a+b*((sliced G U i).card:ℝ)) := by
    have snd (s : V → Bool) (yes : models (sliced G U i) s) : models F s := by
      have full := sound (plug U i s) ((slice_spec ..).mp yes) i
      simpa [plug] using full
    have eq := missing G d w i
    have eq' : m i + ((univ.filter (fun z => models (sliced G U i) (d z))).card:ℝ)=q := by
      dsimp [m,S,U,q]; exact_mod_cast eq
    linarith only [eq',block _ (slice_width G U i wid) snd]
  have ch : (∑ i,(sliced G U i).card:ℝ) ≤ (G.card:ℝ) := by
    exact_mod_cast exact_charge G U (mem_filter.mp hw).2
  have total : (t:ℝ)*(q-(a+b*B)) ≤ ∑ i,m i := by
    have sum := sum_le_sum (s:=univ) (fun i _ => H i)
    simp only [sum_add_distrib,Finset.sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,←mul_sum] at sum
    nlinarith only [sum,mul_le_mul_of_nonneg_left (ch.trans cost) hb]
  have per (i : Fin t) := Phase3.OrderCertificates.sum_options S w i hk (certificates G d w hw wid i)
  have step := sum_le_sum (s:=univ) (fun i _ => per i)
  change (∑ i,∑ π : Order t, ((options S w π i).card:ℝ)) ≤ (t:ℝ)*(o*(q-(q-(a+b*B))/k))
  have eq : (∑ i,o*(q-m i/(k:ℝ)))=o*((t:ℝ)*q-(∑ i,m i)/k) := by
    simp [←mul_sum,sum_sub_distrib,sum_div]
  apply step.trans
  change (∑ i,o*(q-m i/(k:ℝ))) ≤ _
  rw [eq]
  have posK : 0<(k:ℝ) := by exact_mod_cast hk
  have s := (div_le_div_of_nonneg_right total posK.le)
  have right := mul_le_mul_of_nonneg_left s (show 0≤o by dsimp [o]; positivity)
  linear_combination right

end Phase9.TensorCover

namespace Phase9.LogPrefix
open Phase3.BlockOptions Finset
open scoped Classical
private def key {t : ℕ} {A : Type*} (π : Order t) (r : ℕ) (w : Word t A) : Fin t → Option A :=
  fun j => if (π j).val < r then some (w j) else none

private theorem key_eq {t : ℕ} {A : Type*} {π : Order t} {r : ℕ} {v w : Word t A} :
    key π r v = key π r w ↔ ∀ j, (π j).val < r → v j = w j := by
  constructor
  · intro h j hj
    simpa [key, hj] using congrFun h j
  · intro h
    funext j
    by_cases hj : (π j).val < r <;> simp [key, hj, h]

private noncomputable def fiber {t : ℕ} {A : Type*} (S : Finset (Word t A)) (π : Order t)
    (r : ℕ) (w : Word t A) := S.filter fun v => key π r v = key π r w

private theorem next_fiber {t : ℕ} {A : Type*} (S : Finset (Word t A)) (π : Order t)
    (i : Fin t) (w : Word t A) : fiber S π ((π i).val+1) w =
      (fiber S π (π i).val w).filter fun v => v i = w i := by
  ext v
  simp only [fiber, Finset.mem_filter, key_eq]
  constructor
  · rintro ⟨hv,h⟩
    exact ⟨⟨hv,fun j hj => h j (Nat.lt_succ_of_lt hj)⟩, h i (Nat.lt_succ_self _)⟩
  · rintro ⟨⟨hv,h⟩,hi⟩
    refine ⟨hv,fun j hj => ?_⟩
    by_cases he : (π j).val = (π i).val
    · simpa [π.injective (Fin.ext he)] using hi
    · exact h j (by omega)

private theorem labels_eq {t : ℕ} {A : Type*} [Fintype A] (S : Finset (Word t A))
    (π : Order t) (i : Fin t) (w : Word t A) : options S w π i =
      (fiber S π (π i).val w).image (fun v => v i) := by
  ext a
  simp only [options, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image, fiber, key_eq]
  constructor
  · rintro ⟨v,hv,ha,h⟩
    exact ⟨v,⟨hv,h⟩,ha⟩
  · rintro ⟨v,⟨hv,h⟩,ha⟩
    exact ⟨v,hv,ha,h⟩

/-- In a parent fiber of size m, each nonempty child of size c contributes c·(m/c) = m. -/
private theorem row {X A : Type*} (u : Finset X) (val : X → A) :
    (∑ w ∈ u, (u.card:ℝ)/((u.filter fun v => val v = val w).card:ℝ)) =
      ∑ _w ∈ u, ((u.image val).card:ℝ) := by
  rw [← Finset.sum_fiberwise_of_maps_to (fun w (hw : w ∈ u) => Finset.mem_image_of_mem val hw)]
  calc
    _ = ∑ _a ∈ u.image val, (u.card:ℝ) := by
      apply Finset.sum_congr rfl
      intro a ha
      let cell := u.filter fun v => val v = a
      obtain ⟨w,hw,eq⟩ := Finset.mem_image.mp ha
      have pos : 0 < cell.card := Finset.card_pos.mpr ⟨w, Finset.mem_filter.mpr ⟨hw,eq⟩⟩
      calc
        _ = ∑ _x ∈ cell, (u.card:ℝ)/(cell.card:ℝ) := by
          apply Finset.sum_congr rfl
          intro x hx
          rw [(Finset.mem_filter.mp hx).2]
        _ = u.card := by
          simp only [Finset.sum_const, nsmul_eq_mul]
          have h : (cell.card:ℝ) ≠ 0 := by exact_mod_cast pos.ne'
          field_simp
    _ = _ := by simp [mul_comm]

private theorem row_log {X A : Type*} (u : Finset X) (v : X → A) :
    (∑ w∈u, (Real.log u.card - Real.log ((u.filter fun a => v a=v w).card))) ≤
       ∑ _w∈u, Real.log ((u.image v).card) := by
  classical
  by_cases ne : u.Nonempty
  · let m : ℝ := u.card
    let O : ℝ := (u.image v).card
    let c (w : X) : ℝ := (u.filter fun a => v a=v w).card
    have mp : 0<m := by dsimp [m]; exact_mod_cast card_pos.mpr ne
    have op : 0<O := by dsimp [O]; exact_mod_cast card_pos.mpr (ne.image _)
    have each (w) (hw : w∈u) : Real.log m-Real.log (c w)-Real.log O ≤ m/c w/O-1 := by
      have cpos : 0<c w := by dsimp [c]; exact_mod_cast card_pos.mpr (show (u.filter fun a => v a=v w).Nonempty from
        ⟨w,mem_filter.mpr ⟨hw,rfl⟩⟩)
      have h := Real.log_le_sub_one_of_pos (div_pos (div_pos mp cpos) op)
      rwa [Real.log_div (div_ne_zero mp.ne' cpos.ne') op.ne',Real.log_div mp.ne' cpos.ne'] at h
    have rr : (∑ w∈u, m/c w) = (u.card:ℝ)*O := by simpa [m,O,c] using row u v
    have sum := sum_le_sum each
    rw [sum_sub_distrib (g:=fun _ => (1:ℝ)),←sum_div,rr] at sum
    rw [sum_sub_distrib] at sum
    have cancel : (u.card:ℝ)*O/O=(u.card:ℝ) := mul_div_cancel_right₀ _ op.ne'
    rw [cancel] at sum
    simp only [sum_const,nsmul_eq_mul,mul_one,sub_self,sub_nonpos] at sum
    simpa [m,c,O] using sum
  · simp [not_nonempty_iff_eq_empty.mp ne]

private theorem level {t : ℕ} {A : Type*} [Fintype A] (S : Finset (Word t A))
    (π : Order t) (i : Fin t) :
    (∑ w∈S, (Real.log (fiber S π (π i).val w).card-Real.log (fiber S π ((π i).val+1) w).card)) ≤
        ∑ w∈S, Real.log (options S w π i).card := by
  let k := key (A:=A) π (π i).val
  have maps := fun w (hw : w ∈ S) => Finset.mem_image_of_mem k hw
  rw [←sum_fiberwise_of_maps_to maps,←sum_fiberwise_of_maps_to maps (fun w => Real.log (options S w π i).card)]
  apply sum_le_sum
  intro p _
  let u := S.filter fun v => k v=p
  have same (w) (hw : w∈u) : fiber S π (π i).val w = u := by
    have hh : k w=p := (mem_filter.mp hw).2
    change S.filter (fun v => k v=k w)=_
    rw [hh]
  calc
    _ = ∑ w∈u,(Real.log u.card-Real.log (u.filter fun v => v i=w i).card) := by
      apply sum_congr rfl; intro w hw; rw [next_fiber,same w hw]
    _ ≤ ∑ _w∈u,Real.log (u.image fun v => v i).card := row_log u _
    _ = _ := by apply sum_congr rfl; intro w hw; rw [labels_eq,same w hw]

theorem entropy_bound {t : ℕ} {A : Type*} [Fintype A] (S : Finset (Word t A))
    (π : Order t) :
    (S.card:ℝ)*Real.log S.card ≤ ∑ i,∑ w∈S,Real.log (options S w π i).card := by
  classical
  let f (w : Word t A) (r : ℕ) := Real.log (fiber S π r w).card
  have tel (v : ℕ → ℝ) (j : ℕ) : ∑ r∈range j,(v r-v (r+1))=v 0-v j := by
    induction j with
    | zero => simp
    | succ j ih => rw [sum_range_succ,ih]; ring
  have each (w : Word t A) (hw : w∈S) :
      ∑ i : Fin t,(f w (π i).val-f w ((π i).val+1)) = Real.log S.card := by
    have perm := Equiv.sum_comp π (fun j : Fin t => f w j.val-f w (j.val+1))
    rw [perm,Fin.sum_univ_eq_sum_range (fun j : ℕ => f w j - f w (j+1)) t,tel]
    have first : fiber S π 0 w=S := by ext; simp [fiber,key_eq]
    have last : fiber S π t w={w} := by
      ext v
      simp only [fiber,mem_filter,mem_singleton,key_eq]
      exact ⟨fun h => funext fun j => h.2 j (π j).isLt,fun h => by subst v; exact ⟨hw,fun _ _ => rfl⟩⟩
    simp [f,first,last]
  calc
    _ = ∑ _w∈S,Real.log S.card := by simp
    _ = ∑ w∈S, ∑ i : Fin t,(f w (π i).val-f w ((π i).val+1)) := by
      apply sum_congr rfl; intro w hw; exact (each w hw).symm
    _ = _ := sum_comm
    _ ≤ _ := sum_le_sum fun i _ => level S π i

/-- If the uniform accepted word and order have at least L good positions on
average, the fraction is at most β^L. Goodness may depend on the entire word;
what must be bounded is the number of *prefix* options, not the number in the
one-coordinate fiber with the full complement fixed. -/
theorem count {t : ℕ} {A : Type*} [Fintype A] [Nonempty A] (S : Finset (Word t A))
    (good : Order t → Word t A → Finset (Fin t)) (β L : ℝ) (hp : 0<β) (h1 : β≤1)
    (localBound : ∀ π,∀ w∈S,∀ i∈good π w, ((options S w π i).card:ℝ) ≤ β*(Fintype.card A:ℝ))
    (mean : (Fintype.card (Order t):ℝ)*(S.card:ℝ)*L ≤ ∑ π,∑ w∈S,((good π w).card:ℝ)) :
    (S.card:ℝ) ≤ (Fintype.card A:ℝ)^t * β^L := by
  classical
  by_cases ne : S.Nonempty
  · let q : ℝ := Fintype.card A
    let O : ℝ := Fintype.card (Order t)
    let N : ℝ := S.card
    have qp : 0<q := by dsimp [q]; exact_mod_cast Fintype.card_pos
    have op : 0<O := by dsimp [O]; exact_mod_cast Fintype.card_pos
    have np : 0<N := by dsimp [N]; exact_mod_cast card_pos.mpr ne
    have lb : Real.log β≤0 := Real.log_nonpos hp.le h1
    have each (π) (w) (hw : w∈S) (i) :
        Real.log (options S w π i).card ≤ Real.log q + if i∈good π w then Real.log β else 0 := by
      have on : 0<((options S w π i).card:ℝ) := by
        exact_mod_cast card_pos.mpr (show (options S w π i).Nonempty from
          ⟨w i,mem_filter.mpr ⟨mem_univ _,w,hw,rfl,fun _ _ => rfl⟩⟩)
      by_cases yes : i∈good π w
      · rw [if_pos yes,add_comm,←Real.log_mul hp.ne' qp.ne']
        exact Real.log_le_log on (localBound π w hw i yes)
      · rw [if_neg yes,add_zero]
        exact Real.log_le_log on (by dsimp [q]; exact_mod_cast card_le_univ (options S w π i))
    have fixed (π : Order t) : N*Real.log N ≤ N*((t:ℝ)*Real.log q)+(∑ w∈S,((good π w).card:ℝ))*Real.log β := by
      have entry (w) (hw : w∈S) :
          ∑ i,Real.log (options S w π i).card ≤ (t:ℝ)*Real.log q+((good π w).card:ℝ)*Real.log β := by
        have h := sum_le_sum (s:=univ) (fun i _ => each π w hw i)
        simpa [sum_add_distrib,←sum_filter] using h
      have a := entropy_bound S π
      rw [sum_comm] at a
      have b := a.trans (sum_le_sum entry)
      simpa [N,sum_add_distrib,sum_mul] using b
    have fin := sum_le_sum (s:=univ) (fun π _ => fixed π)
    simp only [sum_const,card_univ,nsmul_eq_mul,sum_add_distrib,←sum_mul] at fin
    have scaled := mul_le_mul_of_nonpos_right mean lb
    have E : (O*N)*Real.log N ≤ (O*N)*((t:ℝ)*Real.log q+L*Real.log β) := by
      change O*(N*Real.log N) ≤ O*(N*((t:ℝ)*Real.log q))+(∑ π,∑ w∈S,((good π w).card:ℝ))*Real.log β at fin
      change _ ≤ (O*N*L)*Real.log β at scaled
      linarith only [fin,scaled]
    have z := le_of_mul_le_mul_left E (mul_pos op np)
    apply (Real.log_le_log_iff np (mul_pos (pow_pos qp _) (Real.rpow_pos_of_pos hp _))).mp
    rw [Real.log_mul (pow_ne_zero _ qp.ne') (Real.rpow_pos_of_pos hp _).ne',Real.log_pow,Real.log_rpow hp]
    exact z
  · rw [not_nonempty_iff_eq_empty.mp ne]; simp only [card_empty,Nat.cast_zero]; positivity

end Phase9.LogPrefix
