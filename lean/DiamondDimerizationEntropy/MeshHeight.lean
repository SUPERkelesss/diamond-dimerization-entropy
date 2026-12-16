module

/- Adapted from ice-residual-entropy/lean/IceEntropy/MeshHeight.lean
   (H. Chen's ice project, December 2026). -/

public import DiamondDimerizationEntropy.MeshConvolve

/-! Compare the same horizontal torus at the raw height spacing and
at the compressed spacing. Only one normal component is interpolated. -/

@[expose] public section
namespace DiamondDimerizationEntropy.Mesh
open Finset Prism
open PairGraph (domain Tilt bulkP)
open scoped BigOperators
noncomputable section

variable {G : Type} [AddCommGroup G] {x y : G} {σ : ℕ → Bool}
  {U : Flow G} {T d : ℕ} {r M η : ℝ}

def magnify (d : ℕ) (g : G → ℝ) := fun z => (width d:ℝ)*g z

theorem Free.approx_fine (u : Free x y (width d) σ T U) (s : U.Smooth x y T η)
    {k : ℕ} (hk : k < T*width d) (p : G) (j : Fin 4) :
    |(U.refineFlow x y d T).row (stretch d σ) k p j -
      U.row σ (k / width d) p j| ≤ 4*width d*η := by
  have ht := (Nat.div_lt_iff_lt_mul (Nat.succ_pos (2*d))).mpr hk
  obtain ⟨e,f⟩ := U.tangential x y ht (strip_of k d)
  have a := u.close_b s ht (strip_of k d) p 1 le_rfl
  have l := (abs_nonneg _).trans a
  rw [Flow.row,Flow.row,e,f,stretch]
  exact (marks_near a (by simpa only [sub_self,abs_zero] using l)
    (by simpa only [sub_self,abs_zero] using l) j).trans_eq (by ring)

theorem Flow.Smooth.approx_group (s : U.Smooth x y (T*width d) η)
    (h : U.Div x y 1 (T*width d)) {t : ℕ} (ht : t < T) (p : G) (j : Fin 4) :
    |(U.compress d).row σ t p j -
      groupMarks d (U.row (stretch d σ)) t p j| ≤ 4*width d*η := by
  let M := fun k => marks (σ t) (U.b (k+1) p) (U.j k p) (U.q k p)
  have e : groupMarks d (U.row (stretch d σ)) t p = 𝔼 k ∈ strip d t, M k := by
    apply expect_congr rfl
    intro k hk
    rw [Flow.row,stretch,strip_iff.mp hk]
  have b : |(U.compress d).b (t+1) p - 𝔼 k ∈ strip d t, U.b (k+1) p| ≤ width d*(2*η) := by
    rw [abs_sub_comm]
    exact abs_mean_const (strip_ne d t) (fun k hk => s.variation h ht hk p)
  have l := (abs_nonneg _).trans b
  rw [e,show (𝔼 k ∈ strip d t, M k) = _ from
    (marks_avg (strip_ne d t) (σ t) (fun k => U.b (k+1) p) (fun k => U.j k p)
      (fun k => U.q k p)).symm,Flow.row]
  refine (marks_near b ?_ ?_ j).trans_eq (by ring)
  · exact (by change |(U.compress d).j t p-(U.compress d).j t p| ≤ _; simpa using l)
  · exact (by change |(U.compress d).q t p-(U.compress d).q t p| ≤ _; simpa using l)

variable [Fintype G] {g : G → ℝ}

omit [AddCommGroup G] in
theorem group_energy (a : U.Admits σ (T*width d)) :
    (width d:ℝ)*(∑ t ∈ range T, 𝔼 p, charge (groupMarks d (U.row σ) t p)) ≤
      energy U σ (T*width d) := by
  rw [energy,strip_avg]
  refine mul_le_mul_of_nonneg_left (sum_le_sum fun t ht => ?_) (by positivity)
  rw [expect_comm (strip d t)]
  exact expect_le_expect fun p _ => jensen (strip_ne d t)
    (fun k hk => a k (strip_lt (mem_range.mp ht) hk) p)

omit [AddCommGroup G] in
theorem repeat_energy (U : Flow G) (d T : ℕ) (σ : ℕ → Bool) :
    (∑ k ∈ range (T*width d), 𝔼 p, charge (U.row σ (k / width d) p)) =
      (width d:ℝ)*energy U σ T := by
  rw [strip_avg,energy]
  refine congrArg ((width d:ℝ) * ·) (sum_congr rfl fun t _ => ?_)
  refine (expect_congr rfl fun k hk => ?_).trans (expect_const (strip_ne d t) _)
  rw [strip_iff.mp hk]

omit [AddCommGroup G] in
theorem gain_magnify (U : Flow G) (g : G → ℝ) (d : ℕ) :
    gain U (magnify d g) = (width d:ℝ)*gain U g := by
  simp only [magnify,gain,mul_assoc,mul_expect]

theorem Free.expand (u : Free x y (width d) σ T U) (s : U.Smooth x y T η)
    (bg : ∀ p, |g p| ≤ M) (hr : 0 < r) (hr' : r ≤ 1) (small : 4*width d*η ≤ r/4) :
    ∃ V, Free x y 1 (stretch d σ) (T*width d) V ∧
      (width d:ℝ)*U.value σ T g ≤ V.value (stretch d σ) (T*width d) (magnify d g) +
        width d*r*(M+T*bulkP 0) := by
  let V := U.refineFlow x y d T
  have e : V.b 0 = U.b 0 := funext fun p => by
    simpa only [zero_mul,V] using u.trace (Nat.zero_le T) p
  have b (p) : |V.b 0 p| ≤ 1 := by rw [e]; exact u.base p
  have h (k) (hk : k < T*width d) (p : G) : U.row σ (k / width d) p ∈ domain :=
    u.ok _ ((Nat.div_lt_iff_lt_mul (Nat.succ_pos _)).mpr hk) p
  obtain ⟨adm,le⟩ := recover_energy (U := V) (σ := stretch d σ) h hr hr'
    (fun _ hk p j => (u.approx_fine s hk p j).trans small)
  refine ⟨V.scale (1-r),⟨u.fine_div.scale _,adm,scale_base b hr.le hr'⟩,?_⟩
  rw [repeat_energy] at le
  have reward := gain_scale bg b hr.le
  have eq : gain V g = gain U g := by rw [gain,gain,e]
  rw [eq] at reward
  rw [value_eq,value_eq,gain_magnify]
  rw [Nat.cast_mul T] at le
  linarith only [le,mul_le_mul_of_nonneg_left reward (Nat.cast_nonneg (width d) (α := ℝ))]

end
end DiamondDimerizationEntropy.Mesh
