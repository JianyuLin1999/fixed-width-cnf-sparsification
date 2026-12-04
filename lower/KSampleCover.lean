import MainBound
import DensityRate
import DensityTransport

/-! Exact cover and exponential-rate consequences of a one-output bound.
The premise uses genuine CNFs on the original product of variable sets.
The rate conclusion uses the numbered-variable density feasibility definition. -/
namespace ExactWidth.Cover
open Finset Filter Phase3.StandardModel Phase9.LocalBarrier Phase9.MainBound
open scoped Classical
variable {V : Type*} [Fintype V] [DecidableEq V]

omit [Fintype V] in
/-- One-output counting implies a lower bound on every exact disjunction.
Overlaps amongst different outputs do not change this implication. -/
theorem cover_fraction {t : ℕ} {I : Type*} [Fintype I] (H R : Finset (Finset V))
    (Gs : I → Formula (Fin t × V)) (non : R.Nonempty)
    (safe : ∀ Z∈R,∀ e∈H,¬e⊆Z)
    (cover : ∀ z,models (input t H) z ↔ ∃ a,models (Gs a) z)
    (B : ℝ) (one : ∀ i, ((accepted (Gs i) R).card:ℝ) ≤ (R.card:ℝ)^t*B) :
    1≤(Fintype.card I:ℝ)*B := by
  classical
  let pool := Fintype.piFinset (fun _ : Fin t => R)
  have inside : pool ⊆ univ.biUnion (fun a => accepted (Gs a) R) := by
    intro w hw
    have ok : models (input t H) (eval w) := (input_spec H _).2
      (fun i e he => safe (w i) ((Fintype.mem_piFinset.mp hw) i) e he)
    obtain ⟨a,ha⟩ := (cover _).mp ok
    exact mem_biUnion.mpr ⟨a, mem_univ _, mem_filter.mpr ⟨hw,ha⟩⟩
  have allN := (card_le_card inside).trans card_biUnion_le
  rw [show pool.card=R.card^t from residual_size t R] at allN
  have allR : (R.card:ℝ)^t ≤ ∑ a : I,((accepted (Gs a) R).card:ℝ) := by exact_mod_cast allN
  have upper := allR.trans (sum_le_sum (fun a _ => one a))
  simp only [sum_const,card_univ,nsmul_eq_mul] at upper
  have rp : (0:ℝ)<R.card := by exact_mod_cast card_pos.mpr non
  apply le_of_mul_le_mul_left (a := (R.card:ℝ)^t) _ (pow_pos rp t)
  simpa only [mul_one,mul_left_comm,mul_assoc] using upper

omit [Fintype V] in
theorem input_ok (t k : ℕ) (H : Finset (Finset V))
    (edges : ∀ e∈H,e.card=k) (occ : ∀ v, ∃ e∈H, v∈e) :
    Proper (input t H) ∧ UsesAll (input t H) ∧ (∀ c∈input t H,c.card≤k) := by
  classical
  have parts (c) (hc : c∈input t H) : ∃ i : Fin t,∃ e∈H,emb i e=c := by
    obtain ⟨i,_,e,he,ce⟩ := (by simpa [input,Finset.mem_image] using hc :
      ∃ i∈(univ : Finset (Fin t)),∃ e∈H,emb i e=c)
    exact ⟨i,e,he,ce⟩
  refine ⟨?_,?_,?_⟩
  · intro c hc v _ hn
    obtain ⟨i,e,_,rfl⟩ := parts c hc
    obtain ⟨x,_,eq⟩ := Finset.mem_image.mp hn
    simp at eq
  · rintro ⟨i,v⟩
    obtain ⟨e,he,hv⟩ := occ v
    exact ⟨emb i e,mem_biUnion.mpr ⟨i,mem_univ _,mem_image_of_mem _ he⟩,
      true,mem_image_of_mem _ hv⟩
  · intro c hc
    obtain ⟨i,e,he,rfl⟩ := parts c hc
    rw [emb_size,edges e he]

/-- Removing the arbitrary polynomial factor under the usual model,
including renaming to numbered variables and the condition that all occur. -/
theorem visible_rate (H R : Finset (Finset V)) (k D : ℕ) (β d C ε : ℝ)
    (vp : 0<Fintype.card V) (non : R.Nonempty)
    (bp : 0<β) (dp : 0<d) (cap : C≤D)
    (edges : ∀ e∈H,e.card=k) (occ : ∀ v,∃ e∈H,v∈e)
    (safe : ∀ Z∈R,∀ e∈H,¬e⊆Z)
    (one : ∀ t (G : Formula (Fin t × V)), G.card≤t*Fintype.card V*D →
      (∀ c∈G,c.card≤k) → (∀ z,models G z → models (input t H) z) →
      ((accepted G R).card:ℝ)≤(R.card:ℝ)^t*β^((t:ℝ)/d))
    (hyp : Phase3.DensityRate.SparsifiesAt k C ε) :
    Real.logb 2 β⁻¹ ≤ d*ε*(Fintype.card V:ℝ) := by
  classical
  let h:=Fintype.card V
  let b:=β⁻¹^(1/d)
  have hb : 0<b := Real.rpow_pos_of_pos (inv_pos.mpr bp) _
  have cancel (t : ℕ) : b^t * β^((t:ℝ)/d) = 1 := by
    dsimp [b]
    rw [←Real.rpow_mul_natCast (inv_nonneg.mpr bp.le),Real.inv_rpow bp.le]
    rw [show (1/d)*t=(t:ℝ)/d by ring]
    exact inv_mul_cancel₀ (Real.rpow_pos_of_pos bp _).ne'
  obtain ⟨A,p,hA,oracle⟩ := hyp
  obtain ⟨N,large⟩ := eventually_atTop.mp oracle
  have hbnd : Real.logb 2 b ≤ ε*(h:ℝ) := by
    apply Phase3.DensityRate.rate_of_finite (d:=h) (p:=p) hb hA
    filter_upwards [eventually_ge_atTop N] with t ht
    let n := h*t
    have hn : N ≤ n := ht.trans (Nat.le_mul_of_pos_left t vp)
    let e : (Fin t × V) ≃ Fin n := Fintype.equivFinOfCardEq (by simp [h,n,Nat.mul_comm])
    let F := input t H
    obtain ⟨proper,all,width⟩ := input_ok t k H edges occ
    obtain ⟨M,⟨G,covers,wid,size⟩,time⟩ := large n hn (Phase3.DensityTransport.rename e F)
      (Phase3.DensityTransport.proper e proper)
      (Phase3.DensityTransport.usesAll e all)
      (Phase3.DensityTransport.width e width)
    let G' (o : Fin M) := Phase3.DensityTransport.rename e.symm (G o)
    have cov : ∀ v,models F v ↔ ∃ o,models (G' o) v := by
      intro v
      have a := Phase3.DensityTransport.models_rename e F (v ∘ e.symm)
      have b0 := covers (v ∘ e.symm)
      have H0 : models F v ↔ ∃ o, models (G o) (v ∘ e.symm) := by
        simpa [Function.comp_def] using a.symm.trans b0
      exact H0.trans (exists_congr fun o => (Phase3.DensityTransport.models_rename e.symm (G o) v).symm)
    have sz (o : Fin M) : (G' o).card ≤ t * Fintype.card V * D := by
      have z := (size o).trans (mul_le_mul_of_nonneg_right cap (Nat.cast_nonneg n))
      have ru : ((G o).card:ℝ) ≤ ((t * Fintype.card V * D:ℕ):ℝ) := by
        simpa only [n,h,Nat.cast_mul,mul_comm,mul_left_comm,mul_assoc] using z
      simpa only [G',Phase3.DensityTransport.rename,card_map] using (show (G o).card≤t*Fintype.card V*D by exact_mod_cast ru)
    have lower := cover_fraction H R G' non safe cov (β^((t:ℝ)/d))
      (fun o => one t (G' o) (sz o) (Phase3.DensityTransport.width e.symm (wid o))
        (fun z hz => (cov z).2 ⟨o,hz⟩))
    have frac : b^t*β^((t:ℝ)/d) ≤ (M:ℝ)*β^((t:ℝ)/d) := by
      simpa [cancel] using lower
    exact (le_of_mul_le_mul_right frac (Real.rpow_pos_of_pos bp _)).trans time
  have logs : Real.logb 2 β⁻¹/d ≤ ε*(h:ℝ) := by
    dsimp [b,Real.logb] at hbnd ⊢
    rw [Real.log_rpow (inv_pos.mpr bp)] at hbnd
    convert hbnd using 1; ring
  calc Real.logb 2 β⁻¹ ≤ ε*(h:ℝ)*d := (div_le_iff₀ dp).mp logs
       _ = _ := by dsimp [h]; ring
end ExactWidth.Cover
