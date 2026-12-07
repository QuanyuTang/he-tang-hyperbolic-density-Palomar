module

public import HeTang.Capacity
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Complex.LocallyUniformLimit
import Mathlib.Topology.Connected.LocallyPathConnected
import Mathlib.Topology.Order.MonotoneConvergence

public section

namespace HeTang

open Filter Function Metric Set Topology

/-- The disk-source density on an increasing union of open sets is the
infimum of the densities on the sets in the exhaustion. -/
theorem hyperbolicDensity_iUnion_nat {G : ℕ → Set ℂ} {z : ℂ}
    (hm : Monotone G) (ho : ∀ n, IsOpen (G n)) (hz : z ∈ G 0) :
    hyperbolicDensity (⋃ n, G n) z = ⨅ n, hyperbolicDensity (G n) z := by
  have hz' : z ∈ ⋃ n, G n := mem_iUnion_of_mem 0 hz
  have hzG (n : ℕ) : z ∈ G n := hm (Nat.zero_le n) hz
  have hbounded : BddBelow (range fun n : ℕ ↦ hyperbolicDensity (G n) z) :=
    ⟨0, by rintro _ ⟨n, rfl⟩; exact hyperbolicDensity_nonneg (G n) z⟩
  apply le_antisymm (le_ciInf fun n ↦ hyperbolicDensity_mono (ho n) (hzG n) (subset_iUnion G n))
  apply le_csInf (inverseDiskDerivativeNorms_nonempty (isOpen_iUnion ho) hz')
  rintro _ ⟨r, ⟨⟨f, hf, hmap, hfz, hr⟩, hrpos⟩, rfl⟩
  by_contra! hlt
  let s := r⁻¹
  let q := ⨅ n, hyperbolicDensity (G n) z
  let t := s / ((s + q) / 2)
  have hs : 0 < s := inv_pos.mpr hrpos
  have hq : s < q := hlt
  have htpos : 0 < t := div_pos hs (by linarith)
  have htlt : t < 1 := (div_lt_one (by linarith)).mpr (by linarith)
  have hball : closedBall (0 : ℂ) t ⊆ unitDisk :=
    fun w hw ↦ lt_of_le_of_lt hw htlt
  have hcompact : IsCompact (f '' closedBall (0 : ℂ) t) :=
    (isCompact_closedBall _ _).image_of_continuousOn (hf.continuousOn.mono hball)
  obtain ⟨n, hn⟩ := hcompact.elim_directed_cover G ho
    (by rintro _ ⟨w, hw, rfl⟩; exact hmap (hball hw)) (hm.directed_le)
  let d (w : ℂ) := (t : ℂ) * w
  have hd (w : ℂ) : HasDerivAt d (t : ℂ) w := by
    simpa [d] using (hasDerivAt_id w).const_mul (t : ℂ)
  have hdmap : MapsTo d unitDisk (closedBall 0 t) := by
    intro w hw
    have hw' : ‖w‖ < 1 := by simpa [unitDisk, mem_ball, dist_zero_right] using hw
    rw [mem_closedBall, dist_zero_right, show d w = (t : ℂ) * w from rfl, norm_mul,
      Complex.norm_real, Real.norm_of_nonneg htpos.le]
    exact mul_le_of_le_one_right htpos.le hw'.le
  have hder : ‖deriv (f ∘ d) 0‖ = r * t := by
    have hd0 : d 0 = 0 := by simp [d]
    have hfd := hf.differentiableAt (isOpen_ball.mem_nhds (hd0 ▸ zero_mem_unitDisk))
    rw [(hfd.hasDerivAt.comp 0 (hd 0)).deriv, hd0, norm_mul, ← hr,
      Complex.norm_real, Real.norm_of_nonneg htpos.le]
  have htest : (r * t)⁻¹ ∈ inverseDiskDerivativeNorms (G n) z := by
    refine ⟨r * t, ⟨⟨f ∘ d, hf.comp (fun w _ ↦ (hd w).differentiableAt.differentiableWithinAt)
      (hdmap.mono_right hball), ?_, by simp [d, hfz], hder.symm⟩,
      mul_pos hrpos htpos⟩, rfl⟩
    exact fun w hw ↦ hn ⟨d w, hdmap hw, rfl⟩
  have hbound : q ≤ (r * t)⁻¹ :=
    (ciInf_le hbounded n).trans (csInf_le (inverseDiskDerivativeNorms_bddBelow _ _) htest)
  have hval : (r * t)⁻¹ = (s + q) / 2 := by
    have hmid : 0 < (s + q) / 2 := by linarith
    dsimp only [t, s]
    field_simp [hrpos.ne', hmid.ne']
  rw [hval] at hbound
  linarith

/-- The component at a fixed point commutes with an increasing exhaustion
by open plane sets. A path inside the limiting component has compact image. -/
theorem connectedComponentIn_iUnion_nat {G : ℕ → Set ℂ} {z : ℂ}
    (hm : Monotone G) (ho : ∀ n, IsOpen (G n)) (hz : z ∈ G 0) :
    connectedComponentIn (⋃ n, G n) z = ⋃ n, connectedComponentIn (G n) z := by
  have hz' : z ∈ ⋃ n, G n := mem_iUnion_of_mem 0 hz
  apply Subset.antisymm ?_ (iUnion_subset fun n ↦ connectedComponentIn_mono z (subset_iUnion G n))
  intro w hw
  have hoc : IsOpen (connectedComponentIn (⋃ n, G n) z) :=
    (isOpen_iUnion ho).connectedComponentIn
  have hpc := hoc.isConnected_iff_isPathConnected.mp
    (isConnected_connectedComponentIn_iff.mpr hz')
  obtain ⟨p, hp⟩ := hpc.joinedIn z (mem_connectedComponentIn hz') w hw
  obtain ⟨n, hn⟩ := (isCompact_range p.continuous).elim_directed_cover G ho
    (range_subset_iff.mpr fun t ↦ connectedComponentIn_subset _ _ (hp t)) (hm.directed_le)
  have hzrange : z ∈ range p := ⟨0, p.source⟩
  have hwrange : w ∈ range p := ⟨1, p.target⟩
  have hpconn := (isConnected_range p.continuous).isPreconnected
  exact mem_iUnion_of_mem n (hpconn.subset_connectedComponentIn hzrange hn hwrange)

private theorem norm_deriv_le_extremal_of_mapsTo_closedDisk {G : Set ℂ} {z : ℂ}
    {f : ℂ → ℂ} (ho : IsOpen G) (hz : z ∈ G) (hf : DifferentiableOn ℂ f G)
    (hmap : MapsTo f G (closedBall 0 1)) (hzero : f z = 0) :
    ‖deriv f z‖ ≤ derivativeExtremal G z := by
  have hlim : Tendsto (fun t : ℝ ↦ t * ‖deriv f z‖) (𝓝[<] (1 : ℝ)) (𝓝 ‖deriv f z‖) := by
    simpa only [id_eq, one_mul] using
      (tendsto_id.mono_left (nhdsWithin_le_nhds : 𝓝[<] (1 : ℝ) ≤ 𝓝 1)).mul
        (tendsto_const_nhds (x := ‖deriv f z‖))
  apply le_of_tendsto hlim
  have hpos : Ioi (0 : ℝ) ∈ 𝓝[<] (1 : ℝ) :=
    nhdsWithin_le_nhds (isOpen_Ioi.mem_nhds zero_lt_one)
  filter_upwards [hpos, self_mem_nhdsWithin] with t ht₀ ht
  let g (w : ℂ) := (t : ℂ) * f w
  have hgmap : MapsTo g G unitDisk := by
    intro w hw
    have hfw : ‖f w‖ ≤ 1 := by simpa [mem_closedBall, dist_zero_right] using hmap hw
    change g w ∈ ball (0 : ℂ) 1
    rw [mem_ball, dist_zero_right, show g w = (t : ℂ) * f w from rfl,
      norm_mul, Complex.norm_real, Real.norm_of_nonneg ht₀.le]
    exact (mul_le_of_le_one_right ht₀.le hfw).trans_lt ht
  have hle := norm_deriv_le_derivativeExtremal ho hz (hf.const_mul (t : ℂ))
    hgmap (show g z = 0 by simp [g, hzero])
  have hdg := ((hf.differentiableAt (ho.mem_nhds hz)).hasDerivAt.const_mul (t : ℂ)).deriv
  change deriv g z = _ at hdg
  rw [hdg, norm_mul, Complex.norm_real, Real.norm_of_nonneg ht₀.le] at hle
  exact hle

/-- A uniformly bounded holomorphic family on an increasing exhaustion has a
holomorphic limit along any ultrafilter refining the tails. -/
private theorem exists_ultrafilter_limit_on_iUnion {G : ℕ → Set ℂ} {f : ℕ → ℂ → ℂ}
    (hm : Monotone G) (ho : ∀ n, IsOpen (G n)) (hf : ∀ n, DifferentiableOn ℂ (f n) (G n))
    (hmap : ∀ n, MapsTo (f n) (G n) unitDisk)
    (u : Ultrafilter ℕ) (hu : (u : Filter ℕ) ≤ atTop) :
    ∃ g : ℂ → ℂ, MapsTo g (⋃ n, G n) (closedBall 0 1) ∧
      TendstoLocallyUniformlyOn f g (u : Filter ℕ) (⋃ n, G n) := by
  classical
  have hpoint (x : ℂ) : ∃ y ∈ closedBall (0 : ℂ) 1, x ∈ (⋃ n, G n) →
      Tendsto (fun n ↦ f n x) (u : Filter ℕ) (𝓝 y) := by
    by_cases hx : x ∈ (⋃ n, G n)
    · obtain ⟨m, hmₓ⟩ := mem_iUnion.mp hx
      have hmem : (u.map fun n ↦ f n x : Filter ℂ) ≤ 𝓟 (closedBall (0 : ℂ) 1) := by
        rw [Ultrafilter.coe_map, le_principal_iff]
        exact hu ((eventually_ge_atTop m).mono fun n hn ↦ ball_subset_closedBall (hmap n (hm hn hmₓ)))
      obtain ⟨y, hy, ht⟩ := (isCompact_closedBall (0 : ℂ) 1).ultrafilter_le_nhds _ hmem
      exact ⟨y, hy, fun _ ↦ by rwa [Ultrafilter.coe_map] at ht⟩
    · exact ⟨0, mem_closedBall_self zero_le_one, fun h ↦ (hx h).elim⟩
  choose g hg hgLim using hpoint
  refine ⟨g, fun x _ ↦ hg x, Metric.tendstoLocallyUniformlyOn_iff.mpr ?_⟩
  intro ε hε x hx
  obtain ⟨m, hxₘ⟩ := mem_iUnion.mp hx
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp (ho m) x hxₘ
  let R := r / 2
  have hR : 0 < R := half_pos hr
  have hsmall : ball x R ⊆ G m := (ball_subset_ball (by dsimp [R]; linarith)).trans hball
  have hdist : ∀ᶠ n in (u : Filter ℕ), ∀ y ∈ ball x R,
      dist (f n y) (f n x) ≤ (2 / R) * dist y x := by
    apply hu
    filter_upwards [eventually_ge_atTop m] with n hn y hy
    have hbig : ball x r ⊆ G n := hball.trans (hm hn)
    have hsmall' : ball x R ⊆ G n := hsmall.trans (hm hn)
    have hbound (w : ℂ) (hw : w ∈ ball x R) : ‖deriv (f n) w‖ ≤ 2 / R := by
      have hRR : R + R ≤ r := by dsimp [R]; linarith
      have hwball : ball w R ⊆ G n := (ball_subset_ball'
        ((add_le_add (le_refl R) (mem_ball.mp hw).le).trans hRR)).trans hbig
      refine Complex.norm_deriv_le_div_of_mapsTo_ball ((hf n).mono hwball) ?_ hR
      intro v hv
      have hv' : dist (f n v) 0 < 1 := hmap n (hwball hv)
      have hw' : dist (f n w) 0 < 1 := hmap n (hsmall' hw)
      rw [mem_closedBall]
      calc
        dist (f n v) (f n w) ≤ dist (f n v) 0 + dist 0 (f n w) := dist_triangle _ _ _
        _ ≤ 2 := by rw [dist_comm 0]; linarith
    simpa only [dist_eq_norm] using Convex.norm_image_sub_le_of_norm_deriv_le
      (fun w hw ↦ (hf n).differentiableAt ((ho n).mem_nhds (hsmall' hw)))
      hbound (convex_ball x R) (mem_ball_self hR) hy
  have hgdist (y : ℂ) (hy : y ∈ ball x R) :
      dist (g y) (g x) ≤ (2 / R) * dist y x :=
    le_of_tendsto ((hgLim y (mem_iUnion_of_mem m (hsmall hy))).dist (hgLim x hx))
      (hdist.mono fun _ hn ↦ hn y hy)
  let C := 2 / R
  have hC : 0 < C := div_pos (by norm_num) hR
  let δ := min R (ε / (3 * C))
  have hδ : 0 < δ := lt_min hR (div_pos hε (mul_pos (by norm_num) hC))
  refine ⟨ball x δ, mem_nhdsWithin_of_mem_nhds (ball_mem_nhds x hδ), ?_⟩
  filter_upwards [hdist, Metric.tendsto_nhds.mp (hgLim x hx) (ε / 3) (by positivity)]
    with n hn hnx y hy
  have hyR : y ∈ ball x R := ball_subset_ball (min_le_left _ _) hy
  have hδ' : dist y x < ε / (3 * C) := lt_of_lt_of_le (mem_ball.mp hy) (min_le_right _ _)
  have hterm : C * dist y x < ε / 3 := by
    rw [lt_div_iff₀ (mul_pos (by norm_num) hC)] at hδ'
    nlinarith
  have hgy := hgdist y hyR
  have hfy := hn y hyR
  change dist (g y) (g x) ≤ C * dist y x at hgy
  change dist (f n y) (f n x) ≤ C * dist y x at hfy
  refine (dist_triangle4 (g y) (g x) (f n x) (f n y)).trans_lt ?_
  rw [dist_comm (g x) (f n x), dist_comm (f n x) (f n y)]
  linarith

/-- The disk-valued derivative extremal is continuous along an increasing
exhaustion by open sets. -/
theorem derivativeExtremal_iUnion_nat {G : ℕ → Set ℂ} {z : ℂ}
    (hm : Monotone G) (ho : ∀ n, IsOpen (G n)) (hz : z ∈ G 0) :
    derivativeExtremal (⋃ n, G n) z = ⨅ n, derivativeExtremal (G n) z := by
  have hz' : z ∈ (⋃ n, G n) := mem_iUnion_of_mem 0 hz
  have hzn (n : ℕ) : z ∈ G n := hm (Nat.zero_le n) hz
  have hbdd : BddBelow (range fun n ↦ derivativeExtremal (G n) z) :=
    ⟨0, by rintro _ ⟨n, rfl⟩; exact derivativeExtremal_nonneg (ho n) (hzn n)⟩
  refine le_antisymm (le_ciInf fun n ↦ derivativeExtremal_anti (ho n) (hzn n) (subset_iUnion G n)) ?_
  apply le_of_forall_lt
  intro a ha
  obtain ⟨b, hab, hb⟩ := exists_between ha
  choose f hf hmap hzero hder using fun n ↦
    exists_lt_norm_deriv_of_lt_derivativeExtremal (ho n) (hzn n) (hb.trans_le (ciInf_le hbdd n))
  let u : Ultrafilter ℕ := Ultrafilter.of atTop
  have hu : (u : Filter ℕ) ≤ atTop := Ultrafilter.of_le _
  obtain ⟨g, hgmap, hlim⟩ := exists_ultrafilter_limit_on_iUnion hm ho hf hmap u hu
  have hfn (m : ℕ) : ∀ᶠ n in (u : Filter ℕ), DifferentiableOn ℂ (f n) (G m) :=
    hu ((eventually_ge_atTop m).mono fun n hn ↦ (hf n).mono (hm hn))
  have hlim' (m : ℕ) : TendstoLocallyUniformlyOn f g (u : Filter ℕ) (G m) :=
    hlim.mono (subset_iUnion G m)
  have hg : DifferentiableOn ℂ g (⋃ n, G n) := by
    intro w hw
    obtain ⟨m, hwm⟩ := mem_iUnion.mp hw
    exact (((hlim' m).differentiableOn (hfn m) (ho m)).differentiableAt
      ((ho m).mem_nhds hwm)).differentiableWithinAt
  have hgz : g z = 0 := tendsto_nhds_unique (hlim.tendsto_at hz') (by simp [hzero])
  have hnorm : Tendsto (fun n ↦ ‖deriv (f n) z‖) (u : Filter ℕ) (𝓝 ‖deriv g z‖) :=
    ((hlim' 0).deriv (hfn 0) (ho 0)).tendsto_at hz |>.norm
  exact hab.trans_le ((ge_of_tendsto hnorm (Eventually.of_forall fun n ↦ (hder n).le)).trans
    (norm_deriv_le_extremal_of_mapsTo_closedDisk (isOpen_iUnion ho) hz' hg hgmap hgz))

/-- Continuity of analytic capacity along a decreasing sequence of compact sets. -/
theorem analyticCapacity_iInter_nat {K : ℕ → Set ℂ} (ha : Antitone K)
    (hc : ∀ n, IsCompact (K n)) :
    analyticCapacity (⋂ n, K n) = ⨅ n, analyticCapacity (K n) := by
  have hInv : invertedComplement (⋂ n, K n) = ⋃ n, invertedComplement (K n) := by
    ext w
    by_cases hw : w = 0
    · subst w
      exact ⟨fun _ ↦ mem_iUnion_of_mem 0 (zero_mem_invertedComplement _),
        fun _ ↦ zero_mem_invertedComplement _⟩
    · simp [invertedComplement, hw, not_forall]
  have hm : Monotone (fun n ↦ invertedComplement (K n)) :=
    fun _ _ hij ↦ invertedComplement_anti (ha hij)
  have ho (n : ℕ) : IsOpen (invertedComplement (K n)) := isOpen_invertedComplement (hc n)
  rw [analyticCapacity, hInv, connectedComponentIn_iUnion_nat hm ho
    (zero_mem_invertedComplement _), derivativeExtremal_iUnion_nat
    (fun _ _ hij ↦ connectedComponentIn_mono 0 (hm hij))
    (fun n ↦ (ho n).connectedComponentIn) (mem_connectedComponentIn (zero_mem_invertedComplement _))]
  rfl

/-- The analytic-capacity inequality with a fixed additive term passes to
decreasing compact approximations of the two sets. -/
theorem analyticCapacity_union_add_le_of_outer_approximations {K L : ℕ → Set ℂ} {a : ℝ}
    (hK : Antitone K) (hL : Antitone L) (hcK : ∀ n, IsCompact (K n))
    (hcL : ∀ n, IsCompact (L n))
    (h : ∀ n, analyticCapacity (K n ∪ L n) + a ≤ analyticCapacity (K n) + analyticCapacity (L n)) :
    analyticCapacity ((⋂ n, K n) ∪ (⋂ n, L n)) + a ≤
      analyticCapacity (⋂ n, K n) + analyticCapacity (⋂ n, L n) := by
  have hlim (E : ℕ → Set ℂ) (ha : Antitone E) (hc : ∀ n, IsCompact (E n)) :
      Tendsto (fun n ↦ analyticCapacity (E n)) atTop (𝓝 (analyticCapacity (⋂ n, E n))) := by
    rw [analyticCapacity_iInter_nat ha hc]
    exact tendsto_atTop_ciInf (fun i j hij ↦ analyticCapacity_mono (hc i) (ha hij))
      ⟨0, by rintro _ ⟨n, rfl⟩; exact analyticCapacity_nonneg (hc n)⟩
  have hU : Antitone (fun n ↦ K n ∪ L n) :=
    fun _ _ hij ↦ union_subset_union (hK hij) (hL hij)
  rw [← iInter_union_of_antitone hK hL]
  exact le_of_tendsto_of_tendsto
    ((hlim _ hU (fun n ↦ (hcK n).union (hcL n))).add tendsto_const_nhds)
    ((hlim K hK hcK).add (hlim L hL hcL)) (Eventually.of_forall h)

end HeTang
