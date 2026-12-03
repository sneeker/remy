theory Playback
  imports "HOL-Library.Word"
begin

unbundle bit_operations_syntax

definition wide :: "nat \<Rightarrow> 32 word" where
  "wide b = (let x = word_of_nat (b div 16); y = word_of_nat (b mod 16) in
    x OR push_bit 8 x OR push_bit 16 y OR push_bit 24 y)"

definition lane :: "32 word \<Rightarrow> nat \<Rightarrow> nat" where
  "lane w k = unat (drop_bit (8 * k) w AND 255)"

lemma wide_table:
  "list_all (\<lambda>b. map (lane (wide b)) [0..<4] = [b div 16, b div 16, b mod 16, b mod 16]) [0..<256]"
  by eval

theorem wide_doubles:
  assumes "h < 16" "l < 16"
  shows "map (lane (wide (16 * h + l))) [0..<4] = [h, h, l, l]"
proof -
  have "16 * h + l \<in> set [0..<256]" using assms by simp
  with wide_table have "map (lane (wide (16 * h + l))) [0..<4] =
      [(16 * h + l) div 16, (16 * h + l) div 16, (16 * h + l) mod 16, (16 * h + l) mod 16]"
    unfolding list_all_iff by blast
  then show ?thesis using assms by simp
qed

definition place :: "nat \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> nat" where
  "place y d x k = (60 + 2 * y + d) * 640 + 4 * x + k"

theorem place_bounded:
  assumes "y < 180" "d < 2" "x < 160" "k < 4"
  shows "60 * 640 \<le> place y d x k" "place y d x k < 420 * 640" "420 * 640 \<le> 640 * (480::nat)"
  using assms by (auto simp: place_def)

lemma place_split:
  assumes "x < 160" "k < 4"
  shows "place y d x k div 640 = 60 + 2 * y + d" "place y d x k mod 640 = 4 * x + k"
proof -
  have small: "4 * x + k < 640" using assms by simp
  have shape: "place y d x k = (4 * x + k) + (60 + 2 * y + d) * 640"
    by (simp add: place_def)
  show "place y d x k div 640 = 60 + 2 * y + d"
    unfolding shape using small by (subst div_mult_self1) simp_all
  show "place y d x k mod 640 = 4 * x + k"
    unfolding shape using small by (subst mod_mult_self1) simp
qed

theorem place_injective:
  assumes "d < 2" "x < 160" "k < 4" "d' < 2" "x' < 160" "k' < 4"
    and same: "place y d x k = place y' d' x' k'"
  shows "y = y' \<and> d = d' \<and> x = x' \<and> k = k'"
proof -
  have row: "2 * y + d = 2 * y' + d'"
    using place_split(1)[of x k y d] place_split(1)[of x' k' y' d'] assms by simp
  have column: "4 * x + k = 4 * x' + k'"
    using place_split(2)[of x k y d] place_split(2)[of x' k' y' d'] assms by simp
  have "(2 * y + d) div 2 = y" "(2 * y' + d') div 2 = y'"
    "(2 * y + d) mod 2 = d" "(2 * y' + d') mod 2 = d'"
    "(4 * x + k) div 4 = x" "(4 * x' + k') div 4 = x'"
    "(4 * x + k) mod 4 = k" "(4 * x' + k') mod 4 = k'"
    using assms(1-6) by simp_all
  then show ?thesis using row column by metis
qed

theorem place_covers:
  assumes "60 * 640 \<le> p" "p < 420 * (640::nat)"
  shows "\<exists>y<180. \<exists>d<2. \<exists>x<160. \<exists>k<4. p = place y d x k"
proof -
  define r where "r = p div 640 - 60"
  define c where "c = p mod 640"
  have low: "60 \<le> p div 640"
    using div_le_mono[OF assms(1), of 640] by simp
  have high: "p div 640 < 420"
    using assms(2) by (intro less_mult_imp_div_less) simp
  have rows: "r < 360" using low high by (simp add: r_def)
  have cols: "c < 640" by (simp add: c_def)
  have a: "r div 2 < 180" using rows by (intro less_mult_imp_div_less) simp
  have b: "c div 4 < 160" using cols by (intro less_mult_imp_div_less) simp
  have "60 + 2 * (r div 2) + r mod 2 = p div 640"
    using low by (simp add: r_def add.assoc)
  moreover have "4 * (c div 4) + c mod 4 = c" by simp
  ultimately have "place (r div 2) (r mod 2) (c div 4) (c mod 4) = p div 640 * 640 + c"
    unfolding place_def by (simp only: add.assoc)
  then have "p = place (r div 2) (r mod 2) (c div 4) (c mod 4)"
    by (simp only: c_def div_mult_mod_eq)
  moreover have "r mod 2 < 2" "c mod 4 < 4" by simp_all
  ultimately show ?thesis using a b by blast
qed

definition frame :: "nat \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> nat" where
  "frame fps frames samples = min (samples div 2 * fps div 48000) (frames - 1)"

theorem frame_bounded:
  assumes "0 < frames"
  shows "frame fps frames samples < frames"
proof -
  have "frame fps frames samples \<le> frames - 1"
    unfolding frame_def by (rule min.cobounded2)
  then show ?thesis using assms by linarith
qed

theorem frame_monotone: "s \<le> t \<Longrightarrow> frame fps frames s \<le> frame fps frames t"
  unfolding frame_def by (intro min.mono div_le_mono mult_le_mono) auto

theorem frame_synchronised:
  assumes "samples div 2 * fps div 48000 < frames"
  shows "frame fps frames samples * 48000 \<le> samples div 2 * fps"
    and "samples div 2 * fps < Suc (frame fps frames samples) * 48000"
proof -
  have exact: "frame fps frames samples = samples div 2 * fps div 48000"
    using assms by (simp add: frame_def)
  show "frame fps frames samples * 48000 \<le> samples div 2 * fps"
    unfolding exact by (rule div_times_less_eq_dividend)
  show "samples div 2 * fps < Suc (frame fps frames samples) * 48000"
    unfolding exact mult_Suc
    using dividend_less_div_times[of 48000 "samples div 2 * fps"]
    by (simp only: add.commute zero_less_numeral)
qed

theorem index_recovers:
  assumes "advance < 32"
  shows "(int ((played + advance) mod 32) - int (played mod 32)) mod 32 = int advance"
  using assms by (simp add: zmod_int mod_diff_eq)

function refill :: "nat \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> (nat \<Rightarrow> nat) \<Rightarrow> nat \<times> (nat \<Rightarrow> nat)" where
  "refill chunks played filled slots =
    (if filled < chunks \<and> filled < played + 31
     then refill chunks played (Suc filled) (slots(filled mod 32 := filled))
     else (filled, slots))"
  by pat_completeness auto
termination
  by (relation "measure (\<lambda>(chunks, played, filled, slots). chunks - filled)") auto

declare refill.simps [simp del]

definition ring :: "nat \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> (nat \<Rightarrow> nat) \<Rightarrow> bool" where
  "ring chunks played filled slots \<longleftrightarrow> played \<le> filled \<and> filled \<le> chunks \<and> filled \<le> played + 31 \<and>
    (\<forall>k. played \<le> k \<and> k < filled \<longrightarrow> slots (k mod 32) = k)"

lemma slots_distinct:
  assumes "k < f" "f - k < (32::nat)"
  shows "k mod 32 \<noteq> f mod 32"
proof
  assume "k mod 32 = f mod 32"
  then have "32 dvd f - k"
    using assms(1) mod_eq_dvd_iff_nat[of k f 32] by simp
  then show False
    using assms by (auto dest: dvd_imp_le)
qed

lemma ring_push:
  assumes "ring chunks played filled slots" "filled < chunks" "filled < played + 31"
  shows "ring chunks played (Suc filled) (slots(filled mod 32 := filled))"
proof -
  have distinct: "k mod 32 \<noteq> filled mod 32" if "played \<le> k" "k < filled" for k
    using that assms(3) by (intro slots_distinct) simp_all
  show ?thesis
    using assms distinct by (auto simp: ring_def less_Suc_eq)
qed

theorem refill_ring:
  assumes "ring chunks played filled slots" "refill chunks played filled slots = (filled', slots')"
  shows "ring chunks played filled' slots' \<and> filled' = min chunks (played + 31)"
  using assms
proof (induction chunks played filled slots rule: refill.induct)
  case (1 chunks played filled slots)
  show ?case
  proof (cases "filled < chunks \<and> filled < played + 31")
    case True
    have next_ring: "ring chunks played (Suc filled) (slots(filled mod 32 := filled))"
      using ring_push[OF "1.prems"(1)] True by blast
    have next_run: "refill chunks played (Suc filled) (slots(filled mod 32 := filled)) = (filled', slots')"
      using "1.prems"(2) True by (subst (asm) refill.simps) simp
    show ?thesis
      by (rule "1.IH"[OF True next_ring next_run])
  next
    case False
    have "filled' = filled" "slots' = slots"
      using "1.prems"(2) False by (subst (asm) refill.simps, auto split: if_splits)+
    then show ?thesis
      using "1.prems"(1) False by (auto simp: ring_def)
  qed
qed

theorem ring_start: "ring chunks 0 0 slots"
  by (simp add: ring_def)

theorem ring_consume:
  "ring chunks played filled slots \<Longrightarrow> played \<le> next \<Longrightarrow> next \<le> filled \<Longrightarrow> ring chunks next filled slots"
  by (auto simp: ring_def)

theorem chunk_bounded:
  assumes "k < sound div 65536"
  shows "k * 65536 + 65536 \<le> (sound::nat)"
proof -
  have "Suc k * 65536 \<le> sound div 65536 * 65536"
    using assms by (intro mult_le_mono1) simp
  also have "\<dots> \<le> sound" by (rule div_times_less_eq_dividend)
  finally show ?thesis by simp
qed

definition padded :: "nat \<Rightarrow> nat" where
  "padded sound = sound + (65536 - sound mod 65536)"

theorem padded_chunks:
  shows "padded sound mod 65536 = 0" "65536 \<le> padded sound" "sound < padded sound"
proof -
  have below: "sound mod 65536 < 65536" by simp
  have shape: "padded sound = (sound div 65536 + 1) * 65536"
    unfolding padded_def using div_mult_mod_eq[of sound 65536] below
    by (simp only: add_mult_distrib mult_1)
  show "padded sound mod 65536 = 0" unfolding shape by (rule mod_mult_self2_is_0)
  show "65536 \<le> padded sound" unfolding shape by simp
  show "sound < padded sound" unfolding padded_def using below by linarith
qed

end
