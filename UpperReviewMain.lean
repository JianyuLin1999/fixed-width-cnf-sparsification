import UpperFinal

/-! Exact statement of the lower bound when feasibility is only required on
all-positive inputs of exact width k. Outputs are arbitrary signed CNFs
of width at most k, on the original coordinates. -/
namespace ExactWidth.Review
open Finset Filter Phase3.StandardModel Phase3.DensityRate Phase9.MainBound Phase9.LocalBarrier
open FixedWidthKernel.Scale ExactWidth.Hard
open scoped Classical

def PositiveExact {V : Type*} (k : ℕ) (F : Formula V) : Prop :=
  ∀ c ∈ F, c.card = k ∧ ∀ l ∈ c, l.2 = true

def PositiveFeasible (k : ℕ) (C ε : ℝ) : Prop :=
  ∃ (A : ℝ) (d : ℕ), 0 < A ∧ ∀ᶠ n : ℕ in atTop,
    ∀ F : Formula (Fin n), UsesAll F → PositiveExact k F →
      ∃ M : ℕ, Phase3.DensityRate.Cover F k n C M ∧
        (M : ℝ) ≤ A*(1+(n:ℝ))^d*(2:ℝ)^(ε*n)

private theorem input_positive {V : Type*} [DecidableEq V] (t k : ℕ)
    (H : Finset (Finset V)) (edges : ∀ e∈H,e.card=k) : PositiveExact k (input t H) := by
  classical
  intro c hc
  obtain ⟨i,_,e,he,rfl⟩ := (by simpa [input,Finset.mem_image] using hc :
    ∃ i∈(univ : Finset (Fin t)), ∃ e∈H, emb i e=c)
  refine ⟨(emb_size i e).trans (edges e he),?_⟩
  intro l hl
  obtain ⟨v,_,rfl⟩ := Finset.mem_image.mp hl
  rfl

private theorem positive_rename {V W : Type*} {k : ℕ} {F : Formula V}
    (e : V ≃ W) (hf : PositiveExact k F) :
    PositiveExact k (Phase3.DensityTransport.rename e F) := by
  intro c hc
  obtain ⟨d,hd,rfl⟩ := Finset.mem_map.mp hc
  refine ⟨(Finset.card_map _).trans (hf d hd).1,?_⟩
  rintro ⟨v,b⟩ hl
  exact (hf d hd).2 _ ((Phase3.DensityTransport.mem_lit e d v b).mp hl)

variable {V : Type*} [Fintype V] [DecidableEq V]
private theorem positive_visible_rate (H R : Finset (Finset V)) (k D : ℕ) (β d C ε : ℝ)
    (vp : 0<Fintype.card V) (non : R.Nonempty)
    (bp : 0<β) (dp : 0<d) (cap : C≤D)
    (edges : ∀ e∈H,e.card=k) (occ : ∀ v,∃ e∈H,v∈e)
    (safe : ∀ Z∈R,∀ e∈H,¬e⊆Z)
    (one : ∀ t (G : Formula (Fin t × V)), G.card≤t*Fintype.card V*D →
      (∀ c∈G,c.card≤k) → (∀ z,models G z → models (input t H) z) →
      ((accepted G R).card:ℝ)≤(R.card:ℝ)^t*β^((t:ℝ)/d))
    (hyp : PositiveFeasible k C ε) :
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
    obtain ⟨_,all,_⟩ := ExactWidth.Cover.input_ok t k H edges occ
    obtain ⟨M,⟨G,covers,wid,size⟩,time⟩ := large n hn (Phase3.DensityTransport.rename e F)
      (Phase3.DensityTransport.usesAll e all)
      (positive_rename e (input_positive t k H edges))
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
    have lower := ExactWidth.Cover.cover_fraction H R G' non safe cov (β^((t:ℝ)/d))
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
private theorem positive_discrete_rate (k : ℕ) (hk : 2≤k) : ∀ᶠ u : ℕ in atTop,
    ∀ C ε : ℝ, 0<ε → C≤(budget k u:ℝ) → PositiveFeasible k C ε →
      Real.logb 2 (((k-1:ℕ):ℝ)*(u:ℝ)/k) ≤ 24*(k:ℝ)*ε*(height k u:ℝ) := by
  classical
  filter_upwards [eventually_hard k hk,eventually_ge_atTop k] with u hard hu
  obtain ⟨R,H,_,non,_,_,edges,occ,safe,_,each⟩  := hard
  intro C ε _ cost feasible
  have up : 0<u := by omega
  have kp : 0<k-1 := by omega
  have den : 0<(((k-1:ℕ):ℝ)*u) := mul_pos (by exact_mod_cast kp) (by exact_mod_cast up)
  have bp : 0<fraction k u := div_pos (by exact_mod_cast (show 0<k by omega)) den
  have vp : 0<Fintype.card (V k u) := by simp only [V,height,Fintype.card_fin]; positivity
  have dp : 0<(24*(k:ℝ)) := by positivity
  have rate := positive_visible_rate H R k (budget k u) (fraction k u) (24*k) C ε
    vp non bp dp cost edges occ safe (by
      intro t G hG wid sound
      have raw := (each t).2.1 G (by simpa only [V,Fintype.card_fin] using hG) wid sound
      simpa only [Prefix.models_card,Prefix.assignments_card,Nat.cast_pow] using raw) feasible
  simpa only [fraction,inv_div,V,Fintype.card_fin] using rate

/-- Unconditional lower bound against every feasible density. In particular
there is no external published upper bound among the hypotheses here. -/
theorem positive_density_lower (k : ℕ) (hk : 2≤k) :
    ∃ a δ : ℝ, 0<a ∧ 0<δ ∧ ∀ C ε : ℝ, 0<ε → ε≤δ →
        PositiveFeasible k C ε → a*Optimum.profile k ε≤C :=
  from_discrete_logb k hk (PositiveFeasible k) (positive_discrete_rate k hk)


theorem positive_density_lower_log2 (k : ℕ) (hk : 2≤k) :
    ∃ a δ : ℝ, 0<a ∧ 0<δ ∧ ∀ C ε : ℝ, 0<ε → ε≤δ →
        PositiveFeasible k C ε → a*(Real.logb 2 (1/ε)/ε)^(k-1)≤C := by
  obtain ⟨a,δ,ap,dp,lo⟩ := positive_density_lower k hk
  refine ⟨a*(Real.log 2)^(k-1),δ,mul_pos ap (pow_pos (Real.log_pos (by norm_num)) _),dp,?_⟩
  intro C ε ep es hp
  simpa only [Optimum.profile_base_two,mul_assoc] using lo C ε ep es hp

/-- General signed feasibility in particular covers all positive exact inputs. -/
private theorem signed_implies_positive {k : ℕ} {C ε : ℝ}
    (h : Phase3.DensityRate.SparsifiesAt k C ε) : PositiveFeasible k C ε := by
  obtain ⟨A,d,ap,large⟩ := h
  refine ⟨A,d,ap,?_⟩
  filter_upwards [large] with n oracle
  intro F uses pos
  apply oracle F _ uses (fun c hc => (pos c hc).1.le)
  intro c hc v _ hv
  exact Bool.false_ne_true ((pos c hc).2 (v,false) hv)

/-- All assertions of the headline, with the same pair of constants: the lower
bound on positive-only feasibility, an actual feasible signed density at most
the upper bound, and the two inequalities for the signed feasible infimum. -/
theorem manuscript_theorem_one (k : ℕ) (hk : 2 ≤ k) :
    ∃ a b δ : ℝ, 0 < a ∧ 0 < b ∧ 0 < δ ∧ ∀ ε : ℝ, 0 < ε → ε ≤ δ →
      let L := (Real.logb 2 (1/ε)/ε)^(k-1)
      (∀ C : ℝ, PositiveFeasible k C ε → a*L ≤ C) ∧
      (∃ C ∈ Optimum.feasible k ε, C ≤ b*L) ∧
      a*L ≤ Optimum.density k ε ∧ Optimum.density k ε ≤ b*L := by
  obtain ⟨a,δ,ap,dp,lo⟩ := positive_density_lower_log2 k hk
  obtain ⟨b,σ,bp,sp,up⟩ := Upper.occurrence_upper k hk
  have scale : 0 < (Real.log 2)^(k-1) := pow_pos (Real.log_pos (by norm_num)) _
  refine ⟨a,2*(b*(Real.log 2)^(k-1)),min δ σ,ap,by positivity,lt_min dp sp,?_⟩
  intro ε ep es
  obtain ⟨D,Dworks,Dcost⟩ := up ε ep (es.trans (min_le_right ..))
  let C := 2*(D:ℝ)
  have nn : 0 ≤ C := by dsimp [C]; positivity
  have ok : C ∈ Optimum.feasible k ε := ⟨nn,Phase3.DensityRate.density_of_occurrences Dworks⟩
  let L := (Real.logb 2 (1/ε)/ε)^(k-1)
  have actual : C ≤ 2*(b*(Real.log 2)^(k-1))*L := by
    rw [Optimum.profile_base_two] at Dcost
    dsimp [C,L]
    linarith only [mul_le_mul_of_nonneg_left Dcost (by norm_num : (0:ℝ)≤2)]
  have low (C : ℝ) := lo C ε ep (es.trans (min_le_left ..))
  exact ⟨low,⟨C,ok,actual⟩,Optimum.lower ⟨C,ok⟩ (fun _ _ h => low _ (signed_implies_positive h)),
    (Optimum.upper nn ok.2).trans actual⟩
end ExactWidth.Review
