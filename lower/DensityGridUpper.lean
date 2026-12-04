import DensityRate
import DensityGrid

/-! An upper bound for the explicit grid family. In each block its models
are exactly the union of the k events that one complete row is true. -/

namespace Phase3.DensityGridUpper

open StandardModel DensityGrid

/-- Every clause selecting a variable in each row is true precisely when
at least one row consists entirely of true variables. -/
theorem models_iff_rows {t k h : ℕ} (v : Variable t k h → Bool) :
    models (input t k h) v ↔ ∀ i : Fin t, ∃ j : Fin k, ∀ s : Fin h, v (i,j,s) = true := by
  classical
  constructor
  · intro legal i
    by_contra! no
    choose p hbad using no
    obtain ⟨⟨⟨b,j,s⟩,bit⟩,hm,hv⟩ := legal _ (source_mem i p)
    obtain ⟨rfl,rfl,rfl⟩ := mem_source.mp hm
    simp_all
  · intro rows c hc
    obtain ⟨⟨i,p⟩,_,rfl⟩ := Finset.mem_image.mp hc
    obtain ⟨j,hj⟩ := rows i
    exact ⟨((i,j,p j),true),by simp,hj (p j)⟩

/-- One branch specifies a true row in every block using only unit clauses. -/
def branch {t k h : ℕ} (z : Fin t → Fin k) : Formula (Variable t k h) :=
  Finset.univ.image fun u : Fin t × Fin h => {((u.1,z u.1,u.2),true)}

@[simp] theorem models_branch {t k h : ℕ} (z : Fin t → Fin k) (v : Variable t k h → Bool) :
    models (branch z) v ↔ ∀ i : Fin t, ∀ s : Fin h, v (i,z i,s) = true := by
  constructor
  · intro legal i s
    have hc : {((i,z i,s),true)} ∈ branch z :=
      Finset.mem_image.mpr ⟨(i,s),Finset.mem_univ _,rfl⟩
    obtain ⟨l,hl,hv⟩ := legal _ hc
    simpa only [Finset.mem_singleton.mp hl] using hv
  · intro selected c hc
    obtain ⟨⟨i,s⟩,_,rfl⟩ := Finset.mem_image.mp hc
    exact ⟨((i,z i,s),true), by simp, selected i s⟩

theorem input_card {t k h : ℕ} (hk : 0 < k) :
    (input t k h).card = t*h^k := by
  rw [input, Finset.card_image_of_injective _ (source_injective hk)]
  simp [Cell]

private theorem branch_card {t k h : ℕ} (z : Fin t → Fin k) :
    (branch (h:=h) z).card ≤ t*h := by
  simpa only [branch,Finset.card_univ,Fintype.card_prod,Fintype.card_fin] using
    (Finset.card_image_le (s := Finset.univ (α:=Fin t × Fin h))
      (f := fun u => ({((u.1,z u.1,u.2),true)} : Clause (Variable t k h))))

/-- The k^t branches form an exact cover, with at most t*h unit clauses
on each branch. -/
theorem unit_cover {t k h : ℕ} (hk : 0 < k) :
    DensityRate.Cover (input t k h) k (k*h*t) (1/(k:ℝ)) (k^t) := by
  classical
  have card : Fintype.card (Fin t → Fin k) = k^t := by simp
  let e : (Fin t → Fin k) ≃ Fin (k^t) :=
    (Fintype.equivFin _).trans (finCongr card)
  refine ⟨fun o => branch (e.symm o), ?_, ?_, ?_⟩
  · intro v
    rw [models_iff_rows]
    constructor
    · intro all
      choose z hz using all
      exact ⟨e z, by simpa using hz⟩
    · rintro ⟨o,ho⟩ i
      exact ⟨e.symm o i, (models_branch _ _).mp ho i⟩
  · intro o c hc
    obtain ⟨u,_,rfl⟩ := Finset.mem_image.mp hc
    simpa using (show 1 ≤ k by omega)
  · intro o
    apply (show ((branch (h:=h) (e.symm o)).card:ℝ) ≤ (t:ℝ)*h by
      exact_mod_cast branch_card (h:=h) (e.symm o)).trans
    have kp : (k:ℝ) ≠ 0 := by exact_mod_cast hk.ne'
    push_cast
    rw [one_div]
    field_simp
    exact le_of_eq (by ring)

/-- For the whole grid family a single density coefficient suffices, and
it grows like epsilon to the minus (k-1) for each fixed width. -/
theorem upper {t k h : ℕ} {ε : ℝ} (hk : 2 ≤ k) (he : 0 < ε) :
    ∃ M : ℕ, DensityRate.Cover (input t k h) k (k*h*t)
      (max 1 ((Real.logb 2 k/(ε*k))^(k-1))/k) M ∧
      (M:ℝ) ≤ (2:ℝ)^(ε*((k*h*t:ℕ):ℝ)) := by
  let x := Real.logb 2 k/(ε*k)
  have kn : 0 < k := by omega
  have kp : 0 < (k:ℝ) := by exact_mod_cast kn
  have ek := mul_pos he kp
  have size : ((k*h*t:ℕ):ℝ) = (k:ℝ)*h*t := by push_cast; rfl
  by_cases large : x ≤ h
  · obtain ⟨G,hm,hw,hd⟩ := unit_cover (t:=t) (h:=h) kn
    refine ⟨k^t, ⟨G,hm,hw, ?_⟩, ?_⟩
    · intro o
      apply (hd o).trans
      gcongr
      exact le_max_left _ _
    · have logk : Real.logb 2 k ≤ ε*((k:ℝ)*h) := by
        have hh := (div_le_iff₀ ek).mp large
        nlinarith only [hh]
      have one : (k:ℝ) ≤ (2:ℝ)^(ε*((k:ℝ)*h)) := by
        calc
          (k:ℝ) = (2:ℝ)^(Real.logb 2 k) := (Real.rpow_logb (by norm_num) (by norm_num) kp).symm
          _ ≤ _ := Real.rpow_le_rpow_of_exponent_le (by norm_num) logk
      rw [size, Nat.cast_pow]
      calc
        (k:ℝ)^t ≤ ((2:ℝ)^(ε*((k:ℝ)*h)))^t := pow_le_pow_left₀ kp.le one _
        _ = (2:ℝ)^(ε*((k:ℝ)*h*t)) := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num : (0:ℝ) ≤ 2)]
          congr 1
          ring
  · have side : (h:ℝ) ≤ x := (lt_of_not_ge large).le
    refine ⟨1, ⟨fun _ => input t k h, ?_,fun _ => input_width t k h, ?_⟩, ?_⟩
    · intro v
      simp
    · intro _
      rw [input_card kn, size]
      push_cast
      have hkpow : h^k = h^(k-1)*h := by rw [←pow_succ]; congr 1; omega
      have hkr : (h:ℝ)^k = (h:ℝ)^(k-1)*h := by exact_mod_cast hkpow
      rw [hkr]
      have hle := pow_le_pow_left₀ (Nat.cast_nonneg h) side (k-1)
      have mx := hle.trans (le_max_right 1 (x^(k-1)))
      have identity : (max 1 (x^(k-1)) / k) * ((k:ℝ)*h*t) = (t:ℝ)*(max 1 (x^(k-1)) * h) := by
        field_simp
      rw [show Real.logb 2 k/(ε*k)=x from rfl, identity]
      gcongr
    · have expo : 0 ≤ ε*((k*h*t:ℕ):ℝ) := by positivity
      simpa using (Real.one_le_rpow (by norm_num : (1:ℝ)≤2) expo)

end Phase3.DensityGridUpper
