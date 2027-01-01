// build_flat_unitary_pdf.js
// Builds pure AMS-style HTML + PDF for FlatUnitaryMultiperfect (matching the exact
// layout, typography, KaTeX math, booktabs tables, and SVG figure style of ZhouConjecture.pdf).

const fs = require('fs');
const path = require('path');
const { execSync } = require('child_process');

const OUT_DIR = "G:\\My Codes\\MyLLM\\flat-unitary-multiperfect";
const HTML_PATH = path.join(OUT_DIR, "FlatUnitaryMultiperfect.html");
const PDF_PATH = path.join(OUT_DIR, "FlatUnitaryMultiperfect.pdf");
const SCRATCH_DIR = "C:\\Users\\ratho\\.gemini\\antigravity\\brain\\a03416ed-8a99-47ae-b174-ee8bb28d7765\\scratch";
if (!fs.existsSync(SCRATCH_DIR)) fs.mkdirSync(SCRATCH_DIR, { recursive: true });

// Figure 2: Upper-Bound Collapse Chart vs. F(k) = 2 Wall
const H = 3613 / 1250; // B/2 = 2.8904
const bars = [
  { label: "Step 3: Q prime p \u2265 59  (20/29)", val: H * (20 / 29), color: "#b91c1c" },
  { label: "Step 6: p\u2082 = 11, r \u2260 q  (11, q, r)", val: H * (4 / 5) * (8 / 9) * (20 / 21), color: "#c2410c" },
  { label: "Step 2: a odd, a \u2265 3  (2/3)", val: H * (2 / 3), color: "#1d4ed8" },
  { label: "Step 6: p\u2082 = 23, q  (5 | q+1)", val: H * (8 / 11) * (8 / 9), color: "#4338ca" },
  { label: "Step 5: a \u2261 2 (mod 4), a \u2265 6  (16/25)", val: H * (16 / 25), color: "#0f766e" },
  { label: "Step 6: p\u2082 = 47, q  (5 | q+1)", val: H * (16 / 23) * (8 / 9), color: "#6d28d9" },
  { label: "Step 3: p = 41  (3/5)", val: H * (3 / 5), color: "#475569" },
  { label: "Step 6: p\u2082 = 11, r = q  (110 | q+1)", val: H * (4 / 5) * (20 / 27), color: "#b45309" },
  { label: "Step 4: 5 \u2209 Q  (max {11, 23})", val: H * (4 / 5) * (8 / 11), color: "#047857" },
  { label: "Step 3: p = 29  (4/7)", val: H * (4 / 7), color: "#4f46e5" },
  { label: "Step 1 & 3: 3 \u2224 m  /  9 | (p+1)  (1/2)", val: H * (1 / 2), color: "#64748b" }
];

const xMin = 1.2, xMax = 2.08;
const plotLeft = 244, plotW = 334, plotTop = 48, rowH = 23, barH = 15.5;
const xPos = v => plotLeft + ((v - xMin) / (xMax - xMin)) * plotW;
const svgH = plotTop + bars.length * rowH + 40;

const gridTicks = [1.2, 1.4, 1.6, 1.8, 2.0];
const fig2Svg = `<svg viewBox="0 0 700 ${svgH}" xmlns="http://www.w3.org/2000/svg" style="display:block;width:100%;height:auto;font-family:'Times New Roman',Georgia,serif;">
  <rect width="700" height="${svgH}" fill="#ffffff"/>
  <text x="350" y="19" font-size="12.4" font-weight="bold" text-anchor="middle" fill="#0f172a">Upper Bounds on F(k) Across All Eliminated k = 3 Branches vs. F(k) = 2</text>
  <rect x="${plotLeft}" y="${plotTop - 4}" width="${plotW}" height="${bars.length * rowH + 6}" fill="#f8fafc" stroke="#e2e8f0" stroke-width="0.8"/>
  <text x="${xPos(2.0).toFixed(1)}" y="${plotTop - 10}" font-size="9.6" font-weight="bold" text-anchor="middle" fill="#991b1b">F(k) = 2</text>
  <text x="615" y="${plotTop - 10}" font-size="9.5" font-weight="bold" text-anchor="middle" fill="#1e293b">Bound</text>
  <text x="668" y="${plotTop - 10}" font-size="9.5" font-weight="bold" text-anchor="middle" fill="#065f46">Gap</text>
  ${gridTicks.map(t => {
    const x = xPos(t).toFixed(1);
    const isWall = t === 2.0;
    return `<line x1="${x}" y1="${plotTop - 4}" x2="${x}" y2="${plotTop + bars.length * rowH + 2}" stroke="${isWall ? '#991b1b' : '#cbd5e1'}" stroke-width="${isWall ? '2.0' : '0.8'}" ${isWall ? 'stroke-dasharray="5,3"' : ''}/>
    <text x="${x}" y="${plotTop + bars.length * rowH + 17}" font-size="9.6" text-anchor="middle" font-weight="${isWall ? 'bold' : 'normal'}" fill="${isWall ? '#991b1b' : '#475569'}">${t.toFixed(1)}</text>`;
  }).join('\n  ')}
  ${bars.map((b, i) => {
    const y = plotTop + i * rowH;
    const w = Math.max(0, xPos(b.val) - plotLeft);
    const gap = 2.0 - b.val;
    const rowBg = i % 2 === 1 ? `<rect x="4" y="${(y - 3.5).toFixed(1)}" width="692" height="${rowH}" fill="#f1f5f9" opacity="0.45"/>` : '';
    return `${rowBg}<text x="${plotLeft - 9}" y="${(y + barH - 3.6).toFixed(1)}" font-size="9.6" text-anchor="end" fill="#0f172a">${b.label.replace(/</g, '&lt;').replace(/>/g, '&gt;')}</text>
    <rect x="${plotLeft}" y="${y.toFixed(1)}" width="${w.toFixed(1)}" height="${barH}" rx="2" fill="${b.color}" opacity="0.92"/>
    <text x="615" y="${(y + barH - 3.6).toFixed(1)}" font-size="9.8" font-weight="bold" text-anchor="middle" fill="#0f172a">${b.val.toFixed(4)}</text>
    <text x="668" y="${(y + barH - 3.6).toFixed(1)}" font-size="9.2" text-anchor="middle" fill="#065f46">\u2212${gap.toFixed(4)}</text>`;
  }).join('\n  ')}
  <line x1="${plotLeft}" y1="${plotTop - 4}" x2="${plotLeft}" y2="${plotTop + bars.length * rowH + 2}" stroke="#1e293b" stroke-width="1.2"/>
  <text x="${(plotLeft + plotW / 2).toFixed(1)}" y="${svgH - 6}" font-size="9.4" text-anchor="middle" fill="#475569">Upper bound computed with B/2 = 3613/1250 = 2.8904  (Gap = Bound \u2212 2.0000 &lt; 0 in every case)</text>
</svg>`;

// Figure 1: Full-Width Proof Architecture SVG
const fig1Svg = `<svg viewBox="0 0 700 248" xmlns="http://www.w3.org/2000/svg" style="display:block;width:100%;height:auto;font-family:'Times New Roman',Georgia,serif;">
  <defs>
    <marker id="arrDark" viewBox="0 0 10 10" refX="8.5" refY="5" markerWidth="6.5" markerHeight="6.5" orient="auto-start-reverse">
      <path d="M 0 1.2 L 9 5 L 0 8.8 z" fill="#334155"/>
    </marker>
    <marker id="arrRed" viewBox="0 0 10 10" refX="8.5" refY="5" markerWidth="6.5" markerHeight="6.5" orient="auto-start-reverse">
      <path d="M 0 1.2 L 9 5 L 0 8.8 z" fill="#b91c1c"/>
    </marker>
    <marker id="arrTeal" viewBox="0 0 10 10" refX="8.5" refY="5" markerWidth="6.5" markerHeight="6.5" orient="auto-start-reverse">
      <path d="M 0 1.2 L 9 5 L 0 8.8 z" fill="#0f766e"/>
    </marker>
    <marker id="arrSlate" viewBox="0 0 10 10" refX="8.5" refY="5" markerWidth="6.5" markerHeight="6.5" orient="auto-start-reverse">
      <path d="M 0 1.2 L 9 5 L 0 8.8 z" fill="#475569"/>
    </marker>
    <marker id="arrGreen" viewBox="0 0 10 10" refX="8.5" refY="5" markerWidth="6.5" markerHeight="6.5" orient="auto-start-reverse">
      <path d="M 0 1.2 L 9 5 L 0 8.8 z" fill="#047857"/>
    </marker>
  </defs>

  <rect width="700" height="248" fill="#ffffff"/>
  <text x="350" y="18" font-size="11.7" font-weight="bold" text-anchor="middle" fill="#0f172a">Proof Architecture: Flat Unitary Multiperfect Numbers (k &#x2264; 2)</text>
  <line x1="20" y1="25" x2="680" y2="25" stroke="#e2e8f0" stroke-width="0.9"/>

  <!-- Column 1 -->
  <rect x="14" y="42" width="138" height="106" rx="5" fill="#f8fafc" stroke="#334155" stroke-width="1.3"/>
  <path d="M 14 47 a 5 5 0 0 1 5 -5 h 128 a 5 5 0 0 1 5 5 v 18 h -138 z" fill="#1e293b"/>
  <text x="83" y="55" font-size="8.5" font-weight="bold" text-anchor="middle" fill="#ffffff">1. UNITARY BOUND</text>
  <text x="83" y="79" font-size="9.0" font-weight="bold" text-anchor="middle" fill="#0f172a">n = 2&#x1D43;m, &#x03C3;*(n) = kn</text>
  <text x="83" y="93" font-size="8.1" text-anchor="middle" fill="#475569">a = 0 &#x21D2; n = 1, k = 1</text>
  <line x1="26" y1="101" x2="140" y2="101" stroke="#cbd5e1" stroke-width="0.8"/>
  <text x="83" y="115" font-size="8.2" font-weight="bold" text-anchor="middle" fill="#1e3a8a">F(2&#x1D43;+1)/2&#x1D43; &#x2264; 1</text>
  <text x="83" y="128" font-size="8.0" text-anchor="middle" fill="#334155">B/2 = 3613/1250 = 2.8904</text>
  <text x="83" y="140" font-size="8.2" font-weight="bold" text-anchor="middle" fill="#0f172a">F(k) &#x2264; 2 &#x21D2; k &#x2208; {1, 2, 3}</text>

  <line x1="152" y1="95" x2="174" y2="95" stroke="#334155" stroke-width="1.4" marker-end="url(#arrDark)"/>

  <!-- Column 2 -->
  <rect x="176" y="42" width="148" height="106" rx="5" fill="#eff6ff" stroke="#1d4ed8" stroke-width="1.3"/>
  <path d="M 176 47 a 5 5 0 0 1 5 -5 h 138 a 5 5 0 0 1 5 5 v 18 h -148 z" fill="#1d4ed8"/>
  <text x="250" y="55" font-size="8.5" font-weight="bold" text-anchor="middle" fill="#ffffff">2. k = 3 STRUCTURE</text>
  <text x="250" y="79" font-size="8.9" font-weight="bold" text-anchor="middle" fill="#1e3a8a">3 | m  and  a is even</text>
  <text x="250" y="93" font-size="7.9" text-anchor="middle" fill="#1e40af">a odd &#x21D2; 3 | (2&#x1D43;+1) &#x21D2; &lt; 1.927</text>
  <text x="250" y="105" font-size="7.9" text-anchor="middle" fill="#1e40af">9 | &#x220F;(p+1),  v&#x2083;(p+1) = 1</text>
  <line x1="188" y1="113" x2="312" y2="113" stroke="#93c5fd" stroke-width="0.8"/>
  <text x="250" y="127" font-size="8.4" font-weight="bold" text-anchor="middle" fill="#1e3a8a">Q &#x2286; {5, 11, 23, 47}</text>
  <text x="250" y="140" font-size="8.2" font-weight="bold" text-anchor="middle" fill="#1e3a8a">|Q| &#x2265; 2,  5 &#x2208; Q,  p&#x2082; &#x2208; Q</text>

  <!-- Curved connectors -->
  <path d="M 324 72 C 342 72, 342 58, 358 58" fill="none" stroke="#475569" stroke-width="1.3" marker-end="url(#arrSlate)"/>
  <path d="M 324 95 C 342 95, 342 98, 358 98" fill="none" stroke="#0f766e" stroke-width="1.3" marker-end="url(#arrTeal)"/>
  <path d="M 324 120 C 342 120, 342 140, 358 140" fill="none" stroke="#b91c1c" stroke-width="1.3" marker-end="url(#arrRed)"/>

  <!-- Column 3: Eliminations -->
  <rect x="360" y="40" width="166" height="36" rx="4" fill="#f1f5f9" stroke="#64748b" stroke-width="1.1"/>
  <text x="443" y="54" font-size="8.4" font-weight="bold" text-anchor="middle" fill="#334155">5 &#x2209; Q or p &#x2265; 59</text>
  <text x="443" y="67" font-size="7.9" text-anchor="middle" fill="#475569">p &#x2265; 59: 1.9934 &lt; 2  |  5&#x2209;Q: 1.6817 &lt; 2</text>

  <rect x="360" y="82" width="166" height="36" rx="4" fill="#f0fdfa" stroke="#0f766e" stroke-width="1.1"/>
  <text x="443" y="96" font-size="8.4" font-weight="bold" text-anchor="middle" fill="#115e59">a &#x2261; 2 (mod 4)</text>
  <text x="443" y="109" font-size="7.9" text-anchor="middle" fill="#0f766e">a=2: 120&#x2260;180 | a&#x2265;6: 5|2&#x1D43;+1 &#x21D2; 1.8499</text>

  <rect x="360" y="124" width="166" height="44" rx="4" fill="#fef2f2" stroke="#b91c1c" stroke-width="1.2"/>
  <text x="443" y="138" font-size="8.4" font-weight="bold" text-anchor="middle" fill="#991b1b">a &#x2261; 0 (mod 4): Lockouts</text>
  <text x="443" y="150" font-size="7.8" text-anchor="middle" fill="#b91c1c">5, 11 &#x2224; (2&#x1D43;+1) &#x21D2; 5&#x2192;q, 11&#x2192;r</text>
  <text x="443" y="161" font-size="7.9" font-weight="bold" text-anchor="middle" fill="#7f1d1d">All branches &#x2264; 1.9575 &lt; 2</text>

  <!-- Converging arrows to Col 4 -->
  <path d="M 526 58 C 542 58, 544 82, 558 82" fill="none" stroke="#475569" stroke-width="1.3" marker-end="url(#arrSlate)"/>
  <path d="M 526 100 C 542 100, 544 98, 558 98" fill="none" stroke="#0f766e" stroke-width="1.3" marker-end="url(#arrTeal)"/>
  <path d="M 526 146 C 542 146, 544 114, 558 114" fill="none" stroke="#b91c1c" stroke-width="1.3" marker-end="url(#arrRed)"/>

  <!-- Column 4: Final Theorem -->
  <rect x="560" y="48" width="126" height="96" rx="5" fill="#ecfdf5" stroke="#047857" stroke-width="1.5"/>
  <path d="M 560 53 a 5 5 0 0 1 5 -5 h 116 a 5 5 0 0 1 5 5 v 18 h -126 z" fill="#047857"/>
  <text x="623" y="61" font-size="8.4" font-weight="bold" text-anchor="middle" fill="#ffffff">MAIN THEOREM</text>
  <text x="623" y="88" font-size="11.4" font-weight="bold" text-anchor="middle" fill="#065f46">k &#x2264; 2</text>
  <text x="623" y="102" font-size="8.2" text-anchor="middle" fill="#047857">No flat unitary k-perfect</text>
  <text x="623" y="113" font-size="8.2" text-anchor="middle" fill="#047857">for any k &#x2265; 3</text>
  <line x1="572" y1="121" x2="674" y2="121" stroke="#a7f3d0" stroke-width="0.9"/>
  <text x="623" y="134" font-size="7.7" text-anchor="middle" fill="#064e3b">Lean 4.36.0 &middot; 0 sorrys</text>

  <!-- Bottom Banner: Complete Classification -->
  <rect x="14" y="184" width="672" height="50" rx="5" fill="#f0fdf4" stroke="#047857" stroke-width="1.2"/>
  <text x="350" y="201" font-size="8.9" font-weight="bold" text-anchor="middle" fill="#065f46">Complete Classification (with S. W. Graham, 1989 for k = 2)</text>
  <text x="350" y="216" font-size="8.8" text-anchor="middle" fill="#0f172a">k = 1: { 1 }    &middot;    k = 2: { 6 = 2&middot;3,   60 = 2&#x00B2;&middot;3&middot;5,   87,360 = 2&#x2076;&middot;3&middot;5&middot;7&middot;13 }    &middot;    k &#x2265; 3: &#x2205;</text>
  <text x="350" y="229" font-size="7.8" text-anchor="middle" fill="#065f46">All 3 sharpness witnesses and uniqueness of n = 1 (for k = 1) are formally verified inside FlatUnitaryMultiperfect.lean.</text>
</svg>`;

const html = String.raw`<!DOCTYPE html>
<html lang="en">
<head>
<meta charset="UTF-8"/>
<title>Complete Abundancy Bound for Flat Unitary Multiperfect Numbers</title>
<link rel="stylesheet" href="https://cdn.jsdelivr.net/npm/katex@0.16.11/dist/katex.min.css"/>
<script defer src="https://cdn.jsdelivr.net/npm/katex@0.16.11/dist/katex.min.js"></script>
<script defer src="https://cdn.jsdelivr.net/npm/katex@0.16.11/dist/contrib/auto-render.min.js"
  onload="renderMathInElement(document.body,{delimiters:[{left:'$$',right:'$$',display:true},{left:'$',right:'$',display:false}]});"></script>
<style>
  @page { size: A4; margin: 14mm 15mm 14mm 15mm; }
  * { box-sizing: border-box; }
  body {
    margin: 0;
    padding: 0;
    font-family: "Times New Roman", "Georgia", serif;
    font-size: 9.7pt;
    line-height: 1.44;
    color: #111827;
    background: #fff;
  }
  .paper-container { max-width: 100%; margin: 0 auto; }
  .ams-title-block {
    text-align: center;
    padding-bottom: 8pt;
    border-bottom: 1.5pt solid #111827;
    margin-bottom: 10pt;
  }
  .ams-title {
    font-size: 14.8pt;
    font-weight: 700;
    margin: 0 0 3pt;
    letter-spacing: 0.015em;
    line-height: 1.22;
  }
  .ams-subtitle {
    font-size: 9.9pt;
    font-style: italic;
    color: #374151;
    margin-bottom: 4.5pt;
  }
  .ams-author {
    font-size: 10.2pt;
    font-weight: 600;
    text-transform: uppercase;
    letter-spacing: 0.04em;
  }
  .ams-affil { font-size: 8.9pt; color: #4b5563; margin-top: 1pt; }
  .ams-meta-line { font-size: 8.2pt; color: #4b5563; margin-top: 3pt; line-height: 1.4; }
  .abstract {
    margin: 7pt 8pt 10pt;
    font-size: 9pt;
    line-height: 1.43;
    text-align: justify;
  }
  .abstract strong { text-transform: uppercase; font-size: 8.8pt; letter-spacing: 0.04em; }
  h2 {
    font-size: 10.6pt;
    text-align: center;
    text-transform: uppercase;
    letter-spacing: 0.04em;
    margin: 11pt 0 5pt;
    page-break-after: avoid;
  }
  h3 { font-size: 9.8pt; font-weight: 700; margin: 9pt 0 3.5pt; page-break-after: avoid; }
  p { text-align: justify; margin: 0 0 5.5pt; }
  .env {
    margin: 7.5pt 0;
    padding: 6pt 10pt;
    border-left: 2.5px solid #1f2937;
    background: #f9fafb;
    page-break-inside: avoid;
  }
  .env-title { font-weight: 700; font-style: normal; display: block; margin-bottom: 3pt; }
  .env-body { font-style: italic; }
  .proof { margin: 7pt 0 11pt; text-align: justify; }
  .proof-label { font-style: italic; font-weight: 600; }
  .qed { float: right; font-style: normal; }
  .katex-display { margin: 7pt 0 !important; }
  table {
    width: 100%;
    border-collapse: collapse;
    margin: 9pt 0 11pt;
    font-size: 8.7pt;
    page-break-inside: avoid;
  }
  caption {
    font-size: 8.8pt;
    font-weight: 600;
    margin-bottom: 4pt;
    text-align: center;
    color: #1f2937;
  }
  th, td {
    border-top: 1px solid #d1d5db;
    border-bottom: 1px solid #d1d5db;
    padding: 4pt 6pt;
    text-align: left;
  }
  thead th {
    border-top: 1.5px solid #111827;
    border-bottom: 1.2px solid #111827;
    font-weight: 700;
  }
  tbody tr:last-child td { border-bottom: 1.5px solid #111827; }
  .fig {
    margin: 9pt 0 11pt;
    padding: 6pt 7pt 5pt;
    border: 1px solid #e5e7eb;
    background: #fff;
    page-break-inside: avoid;
  }
  .fig-caption {
    font-size: 8.5pt;
    color: #374151;
    margin-top: 5pt;
    text-align: center;
    line-height: 1.38;
  }
  ol, ul { margin: 4pt 0 8pt 18pt; padding: 0; }
  li { margin-bottom: 3.5pt; text-align: justify; }
  .step-hdr { font-weight: 700; }
  code { font-family: "Consolas", "Courier New", monospace; font-size: 8.4pt; }
  .verify-box {
    margin: 9pt 0;
    padding: 7pt 10pt;
    background: #f8fafc;
    border: 1px solid #cbd5e1;
    font-family: "Consolas", "Courier New", monospace;
    font-size: 8.0pt;
    line-height: 1.48;
    page-break-inside: avoid;
  }
  .bib { font-size: 8.9pt; line-height: 1.46; }
  .bib p { padding-left: 20pt; text-indent: -20pt; margin-bottom: 4pt; }
  a { color: #1d4ed8; text-decoration: none; }
</style>
</head>
<body>
<div class="paper-container">

<header class="ams-title-block">
  <h1 class="ams-title">Complete Abundancy Bound for Flat Unitary Multiperfect Numbers</h1>
  <div class="ams-subtitle">A Logarithm-Free Resolution and Standalone Lean 4.36.0 Verification</div>
  <div class="ams-author">Udaybhansinh Rathod</div>
  <div class="ams-affil">Independent Researcher, Gujarat, India</div>
  <div class="ams-meta-line">
    DOI: <a href="https://doi.org/10.5281/zenodo.25867263">10.5281/zenodo.25867263</a> &nbsp;&middot;&nbsp;
    ORCID: <a href="https://orcid.org/0009-0005-5042-4586">0009-0005-5042-4586</a> &nbsp;&middot;&nbsp;
    Portal: <a href="https://udayrathod.com/math">udayrathod.com/math</a> &nbsp;&middot;&nbsp;
    Preprint (January 2027)<br/>
    MSC 2020: 11A25, 11A05, 11A41, 03B35 &nbsp;&middot;&nbsp;
    Formal Artifact: <code>FlatUnitaryMultiperfect.lean</code> (Standalone Lean 4.36.0, 0 <code>sorry</code>s)
  </div>
</header>

<section class="abstract">
  <strong>Abstract.</strong> A positive integer $d$ dividing $n$ is a <em>unitary divisor</em> if $\gcd(d, n/d) = 1$, and $\sigma^*(n) = \sum_{d \parallel n} d$ denotes the sum of the unitary divisors of $n$. Call $n$ <em>flat</em> if its odd part is squarefree, i.e., $n = 2^a m$ with $a \ge 0$ and $m \ge 1$ odd and squarefree, and <em>unitary $k$-perfect</em> if $\sigma^*(n) = kn$ for an integer $k \ge 1$. In 1989, S. W. Graham classified all flat unitary $2$-perfect numbers as $\{6, 60, 87{,}360\}$. For $k \ge 3$, no unitary $k$-perfect number is known, and Hagis (1984) proved any example must be even, exceed $10^{102}$, and have at least $45$ odd prime factors. In this note we prove unconditionally that no flat unitary $k$-perfect number exists for any $k \ge 3$, i.e., every flat unitary multiperfect number satisfies $k \le 2$. Moreover, $n = 1$ is the unique such number with $k = 1$, and combining with Graham's 1989 classification yields the complete list of all flat unitary multiperfect numbers for all $k \ge 1$: $\{1, 6, 60, 87{,}360\}$. Our proof is completely elementary and logarithm-free, adapting the completely multiplicative $F$-operator, the tightened Weierstrass Mersenne ceiling $B = 3613/625 = 5.7808$, and even-order modular lockouts. Notably, the tightened bound $B = 5.7808$ (rather than $6$) is indispensable: both the tightest single-prime cap ($p \ge 59$, bound $1.9934 < 2$) and the tightest cascade branch ($a \equiv 0 \pmod 4$, $p_2 = 11$, $r \ne q$, bound $1.9575 < 2$) fail under $B = 6$. The full theorem, uniqueness of $n = 1$, and all three sharpness witnesses are formally verified in standalone Lean 4.36.0 (<code>FlatUnitaryMultiperfect.lean</code>) with zero external dependencies, zero <code>sorry</code>s, zero <code>native_decide</code>, and zero warnings.
</section>

<h2>1. Introduction</h2>
<p>Let $\sigma^*(n) = \sum_{d \mid n,\, \gcd(d,n/d)=1} d$ denote the sum of the positive unitary divisors of a positive integer $n$. Because $\sigma^*$ is multiplicative with $\sigma^*(p^e) = p^e + 1$ for every prime power $p^e$ ($e \ge 1$), it agrees with the ordinary sum-of-divisors function $\sigma$ on odd squarefree integers while replacing $2^{a+1} - 1$ by $2^a + 1$ at the $2$-adic factor. A positive integer $n$ is <em>unitary $k$-perfect</em> (or <em>unitary multiperfect of abundancy $k$</em>) if $\sigma^*(n) = kn$ for an integer $k \ge 1$.</p>
<p>Following Zhou [5], Basdekis [3], and Rathod [4], a positive integer $n$ is called <em>flat</em> if</p>
$$n = 2^a m, \qquad a \ge 0,\quad m \ge 1 \text{ odd and squarefree.}$$
<p>In 1989, S. W. Graham [1] proved that the only flat unitary $2$-perfect numbers are $6 = 2 \cdot 3$, $60 = 2^2 \cdot 3 \cdot 5$, and $87{,}360 = 2^6 \cdot 3 \cdot 5 \cdot 7 \cdot 13$. For $k \ge 3$, Hagis [2] showed that any unitary $k$-perfect number (flat or not) must be even, exceed $10^{102}$, and have at least $45$ distinct odd prime factors; no example is known.</p>

<div class="env">
  <span class="env-title">Theorem 1.1 (Main Theorem).</span>
  <span class="env-body">Every flat unitary multiperfect number $n = 2^a m$ ($a \ge 0$, $m \ge 1$ odd and squarefree, $\sigma^*(n) = kn$ for an integer $k \ge 1$) satisfies $k \le 2$. Moreover, the unique such number with $k = 1$ is $n = 1$, and the bound $k \le 2$ is sharp, witnessed by $n \in \{6, 60, 87{,}360\}$.</span>
</div>

<div class="env">
  <span class="env-title">Corollary 1.2 (Complete Classification).</span>
  <span class="env-body">Combined with S. W. Graham's theorem [1] for $k = 2$, the complete set of all flat unitary multiperfect numbers for all $k \ge 1$ is $\{1, 6, 60, 87{,}360\}$.</span>
</div>

<div class="fig">
  ${fig1Svg}
  <div class="fig-caption"><strong>Figure 1.</strong> Proof architecture for Theorem 1.1. The odd factor $2^a + 1$ cuts the Mersenne ceiling in half ($B/2 = 2.8904$), restricting $k \le 3$. Modular lockouts force $k = 3$ into finite branches that all collapse strictly below $F(k) = 2$.</div>
</div>

<h2>2. The Operator $F$, Mersenne Ceiling, and Lockouts</h2>
<p>For a flat integer $n = 2^a m$ with $m = \prod_{p \in P} p$ ($P$ a finite set of distinct odd primes), we have $\sigma^*(n) = (2^a + 1)\prod_{p \in P}(p + 1)$ for $a \ge 1$ and $\sigma^*(n) = \prod_{p \in P}(p + 1)$ for $a = 0$. Define the completely multiplicative operator $F : \mathbb{N}_{\ge 1} \to \mathbb{N}_{\ge 1}$ on primes by $F(2) = 2$ and $F(q) = q - 1$ for every odd prime $q$, and set $\rho(p) := F(p + 1)/(p - 1)$ for every odd prime $p$. Applying $F$ to $\sigma^*(n) = kn$ (for $a \ge 1$) and dividing by $F(n) = 2^a \prod_{p \in P}(p - 1)$ yields the unitary master identity:</p>
$$F(k) = \frac{F(2^a + 1)}{2^a} \prod_{p \in P} \rho(p).$$

<div class="env">
  <span class="env-title">Lemma 2.1 (Pointwise Drops and Prime-Divisor Caps).</span>
  <span class="env-body">
    <ol style="margin:3pt 0 0 16pt;">
      <li>If $x \ge 3$ is odd, then $F(x) \le x - 1$. In particular, for every $a \ge 1$, $F(2^a + 1) \le 2^a$.</li>
      <li>If $x$ is odd and $q \ge 3$ is an odd prime with $q \mid x$ and $x > q$, then writing $x = qy$ ($y \ge 3$ odd) yields $F(x) = (q - 1)F(y) \le (q - 1)(y - 1) = \frac{q-1}{q}(x - q)$, i.e., $q F(x) \le (q - 1)(x - q)$. In particular, if $x = 2^a + 1 > q$, then $F(2^a + 1)/2^a < (q - 1)/q$.</li>
      <li>If distinct odd primes $q_1, \dots, q_s$ divide $x \ge 1$ with $q_i^{v_i} \mid x$, then $F(x) \le x \prod_{i=1}^s ((q_i - 1)/q_i)^{v_i}$.</li>
      <li>Every non-Mersenne odd prime $p$ satisfies $\rho(p) \le 1$. If $5 \mid (p + 1)$, then $\rho(p) \le 8/9$; if $11 \mid (p + 1)$, then $\rho(p) \le 20/21$.</li>
    </ol>
  </span>
</div>

<div class="env">
  <span class="env-title">Lemma 2.2 (Tight Weierstrass Mersenne Bound, [4]).</span>
  <span class="env-body">For any finite set $M$ of Mersenne primes, excluding $2^{11} - 1 = 23 \cdot 89$ and bounding the tail $t - 1 \ge 16$ via the finite Weierstrass inequality $\prod_{j \in J}(1 - 2^{-j}) > 1 - 2^{-15} = 32767/32768$ gives
  $$2 \prod_{p \in M} \rho(p) < 2 \cdot 2 \cdot \frac{4}{3} \cdot \frac{16}{15} \cdot \frac{64}{63} \cdot \frac{4096}{4095} \cdot \frac{32768}{32767} < \frac{3613}{625} = 5.7808 =: B.$$
  Consequently, combining with Lemma 2.1(1) and (4), for any flat unitary $k$-perfect number $n = 2^a m$ ($a \ge 1$) and any finite subset $S \subseteq P$ of non-Mersenne primes,
  $$F(k) < \frac{B}{2} \cdot \frac{F(2^a + 1)}{2^a} \prod_{p \in S} \rho(p) \le \frac{B}{2} \prod_{p \in S} \rho(p), \qquad \frac{B}{2} = \frac{3613}{1250} = 2.8904.$$
  If $3 \notin P$, omitting $\rho(3) = 2$ yields $F(k) < B/4 = 1.4452$.</span>
</div>

<div class="env">
  <span class="env-title">Lemma 2.3 (Modular Lockouts for $2^a + 1$).</span>
  <span class="env-body">
    (1) If $a$ is even, then $2^a \equiv 1 \pmod 3$, so $3 \nmid (2^a + 1)$. &nbsp;
    (2) If $a \equiv 0 \pmod 4$, then $2^a \equiv 1 \pmod 5$, so $5 \nmid (2^a + 1)$. &nbsp;
    (3) If $a$ is even, then $2^a \bmod 11 \in \{1, 3, 4, 5, 9\}$, so $11 \nmid (2^a + 1)$. &nbsp;
    (4) If $a$ is odd, then $3 \mid (2^a + 1)$; if $a \equiv 2 \pmod 4$, then $5 \mid (2^a + 1)$.
  </span>
</div>

<div class="env">
  <span class="env-title">Lemma 2.4 (Case $a = 0$).</span>
  <span class="env-body">If $n = m$ is odd and squarefree ($a = 0$) and $\sigma^*(m) = km$ ($k \ge 1$), then $k = 1$ and $m = 1$.</span>
</div>
<div class="proof">
  <span class="proof-label">Proof.</span> Let $m = \prod_{p \in P} p$ with $r = |P|$. If $r \ge 1$, then $2^r \mid \prod_{p \in P}(p + 1) = km$ with $m$ odd gives $2^r \mid k$, so $k \ge 2^r$. Meanwhile $p \ge 3$ implies $3(p + 1) \le 4p$, giving $3^r k \le 4^r$. Hence $6^r = 3^r \cdot 2^r \le 3^r k \le 4^r$, contradicting $r \ge 1$. Thus $P = \emptyset$, $m = 1$, and $k = 1$. <span class="qed">&#x25A1;</span>
</div>

<h2>3. Proof of Theorem 1.1</h2>
<div class="proof">
  <span class="proof-label">Proof.</span> Write $n = 2^a m$ with $m = \prod_{p \in P} p$ odd and squarefree. If $a = 0$, Lemma 2.4 yields $n = 1$ and $k = 1$. Assume $a \ge 1$. For $k = 1$, since $2^a + 1 > 2^a$ and $p + 1 > p$, we have $\sigma^*(n) > n$, impossible. Hence $n = 1$ is the unique flat unitary $1$-perfect number.

  <p style="margin-top:4pt;">Applying Lemma 2.2 with $S = \emptyset$ yields $F(k) < B/2 = 2.8904$, so $F(k) \le 2$. Because $F(q) \ge 2$ for every prime $q$ and $F(q) \ge 4$ for every prime $q \ge 5$, every $k \ge 4$ satisfies $F(k) \ge 3$. Thus $k \in \{1, 2, 3\}$. Assume for contradiction that $k = 3$ (so $F(3) = 2$ and $(2^a + 1)\prod_{p \in P}(p + 1) = 3 \cdot 2^a \prod_{p \in P} p$).</p>

  <ol>
    <li><span class="step-hdr">$3 \in P$.</span> If $3 \notin P$, Lemma 2.2 gives $2 = F(3) < B/4 = 1.4452$, contradiction.</li>
    <li><span class="step-hdr">$a$ is even.</span> Suppose $a$ is odd. If $a = 1$, then $\prod(p + 1) = 2\prod p$, so $2^{|P|} \mid 2 \implies |P| \le 1$; since $3 \in P$, $P = \{3\}$, giving $4 = 6$, contradiction. If $a \ge 3$, Lemma 2.3(4) gives $3 \mid (2^a + 1)$ with $2^a + 1 \ge 9 > 3$, so Lemma 2.1(2) gives $F(2^a + 1)/2^a < 2/3$ and Lemma 2.2 yields $2 < \frac{B}{2} \cdot \frac{2}{3} = \frac{3613}{1875} \approx 1.9269 < 2$, contradiction.</li>
    <li><span class="step-hdr">Restricting $Q := \{p \in P : p \ge 5,\; 3 \mid (p + 1)\}$.</span> Every $p \in Q$ is non-Mersenne. If $9 \mid (p + 1)$, then $18 \mid (p + 1) \implies p \ge 17$, so $\rho(p) \le \frac{4}{9} \cdot \frac{18}{16} = \frac{1}{2}$, giving $2 < B/4 = 1.4452$. Thus $v_3(p + 1) = 1$. If $p \ge 59$, then $\rho(p) \le \frac{2}{3} \cdot \frac{60}{58} = \frac{20}{29}$, giving
    $$2 < \frac{B}{2} \cdot \frac{20}{29} = \frac{7226}{3625} \approx 1.9934 < 2,$$
    contradiction. (With $B = 6$, this bound is $60/29 \approx 2.0690 > 2$, which fails.) Of the remaining primes $\{5, 11, 23, 29, 41, 47\}$ with $3 \parallel (p + 1)$, both $p = 29$ ($\rho(29) = 4/7 \implies 1.6517 < 2$) and $p = 41$ ($\rho(41) = 3/5 \implies 1.7342 < 2$) are excluded. Hence $Q \subseteq \{5, 11, 23, 47\}$.</li>
    <li><span class="step-hdr">$|Q| \ge 2$, $5 \in Q$, and $\exists p_2 \in Q \cap \{11, 23, 47\}$.</span> Since $3 \in P$, $9 \mid 3 \cdot 2^a \prod P = (2^a + 1)\prod(p + 1)$. By Lemma 2.3(1), $3 \nmid (2^a + 1)$, so $9 \mid \prod(p + 1)$. Since $3 \nmid (3 + 1)$ and $v_3(p + 1) = 1$ on $Q$, we get $|Q| \ge 2$. If $5 \notin Q$, picking two distinct primes in $Q \subseteq \{11, 23, 47\}$ gives $2 < \frac{B}{2} \cdot \frac{4}{5} \cdot \frac{8}{11} \approx 1.6817 < 2$, contradiction. Thus $5 \in Q \subseteq P$ and there exists $p_2 \in Q \cap \{11, 23, 47\}$ with $\rho(p_2) \le 4/5$.</li>
    <li><span class="step-hdr">Subcase $a \equiv 2 \pmod 4$.</span> If $a = 2$, then $5\prod(p + 1) = 12\prod p$; since $3\prod p$ is odd, $2^{|P|} \mid 4 \implies |P| \le 2$. Because $3, 5 \in P$, $P = \{3, 5\}$, giving $120 = 180$, contradiction. If $a \ge 6$, Lemma 2.3(4) gives $5 \mid (2^a + 1)$ with $2^a + 1 \ge 65 > 5$, so Lemma 2.1(2) gives $F(2^a + 1)/2^a < 4/5$. Combining with $\rho(p_2) \le 4/5$ yields $2 < \frac{B}{2} \cdot \frac{4}{5} \cdot \frac{4}{5} = \frac{57808}{31250} \approx 1.8499 < 2$, contradiction.</li>
    <li><span class="step-hdr">Subcase $a \equiv 0 \pmod 4$.</span> By Lemma 2.3(2)--(3), $5 \nmid (2^a + 1)$ and $11 \nmid (2^a + 1)$. Since $5 \in P$, some non-Mersenne prime $q \in P \setminus Q$ satisfies $5 \mid (q + 1)$, so $\rho(q) \le 8/9$ by Lemma 2.1(4).
    <ul style="margin-top:3pt;margin-bottom:2pt;">
      <li>$p_2 = 23$: $2 < \frac{B}{2} \cdot \frac{8}{11} \cdot \frac{8}{9} \approx 1.8685 < 2$, contradiction.</li>
      <li>$p_2 = 47$: $2 < \frac{B}{2} \cdot \frac{16}{23} \cdot \frac{8}{9} \approx 1.7873 < 2$, contradiction.</li>
      <li>$p_2 = 11$: since $11 \in P$ and $11 \nmid (2^a + 1)$, some non-Mersenne prime $r \in P$ ($r \ne 11$) satisfies $11 \mid (r + 1)$. If $r = q$, then $110 \mid (q + 1) \implies q \ge 109$, so $\rho(q) \le \frac{4}{5} \cdot \frac{10}{11} \cdot \frac{110}{108} = \frac{20}{27}$, yielding $2 < \frac{B}{2} \cdot \frac{4}{5} \cdot \frac{20}{27} \approx 1.7128 < 2$. If $r \ne q$, then $\{11, q, r\}$ are distinct non-Mersenne primes with $\rho(r) \le 20/21$, yielding
      $$2 < \frac{B}{2} \cdot \frac{4}{5} \cdot \frac{8}{9} \cdot \frac{20}{21} = \frac{2312320}{1181250} \approx 1.9575 < 2,$$
      contradiction. (With $B = 6$, this bound is $128/63 \approx 2.0317 > 2$, which fails.)</li>
    </ul></li>
  </ol>
  Every case contradicts $F(3) = 2$, so $k \le 2$ unconditionally. <span class="qed">&#x25A1;</span>
</div>

<div class="fig">
  ${fig2Svg}
  <div class="fig-caption"><strong>Figure 2.</strong> Exact rational upper bounds on $F(k)$ for every eliminated $k = 3$ branch compared against $F(k) = 2$. The tightest single-prime restriction (Step 3, $p \ge 59$) clears $2$ by a margin of $0.0066$, and the tightest cascade branch (Step 6, $p_2 = 11, r \ne q$) clears $2$ by $0.0425$. Both fail if $B = 6$ is used in place of $B = 3613/625 = 5.7808$.</div>
</div>

<h2>4. Sharpness and Standalone Lean 4.36.0 Verification</h2>
<p>The entire proof of Theorem 1.1 has been formally verified in the standalone file <code>FlatUnitaryMultiperfect.lean</code> (2,984 lines, 142,094 bytes, 149 declarations, Lean 4.36.0, zero external dependencies, zero <code>sorry</code>, zero <code>admit</code>, zero custom axioms, zero <code>native_decide</code>, zero compiler warnings). All textbook definitions (<code>IsPrime</code>, <code>unitaryDivisors</code>, <code>sigmaStar</code>, <code>IsSquarefree</code>, <code>IsFlatUnitaryMultiperfect</code>) are stated directly at the top of the file, and every rational inequality is cleared to exact natural-number arithmetic.</p>

<div class="verify-box">
Command: lean FlatUnitaryMultiperfect.lean  (exit code 0, 0 warnings, 11 s)<br/>
SHA-256: A8635354F0913E6F117268099C984CCB1E6E426C1D2846415905926953C80BD9<br/>
'FlatUnitaryMultiperfect.flat_unitary_abundancy_le_two' depends on axioms: [propext, Classical.choice, Quot.sound]<br/>
'FlatUnitaryMultiperfect.flat_unitary_k_eq_one' depends on axioms: [propext, Classical.choice, Quot.sound]<br/>
'FlatUnitaryMultiperfect.flat_unitary_two_perfect_6' depends on axioms: [propext, Classical.choice, Quot.sound]<br/>
'FlatUnitaryMultiperfect.flat_unitary_two_perfect_60' depends on axioms: [propext, Classical.choice, Quot.sound]<br/>
'FlatUnitaryMultiperfect.flat_unitary_two_perfect_87360' depends on axioms: [propext, Classical.choice, Quot.sound]<br/>
'FlatUnitaryMultiperfect.flat_unitary_abundancy_sharp' depends on axioms: [propext, Classical.choice, Quot.sound]
</div>

<table>
  <caption>Table 1. Verified flat unitary $2$-perfect sharpness witnesses (Graham [1]).</caption>
  <thead>
    <tr><th>$n$</th><th>Factorization</th><th>$\sigma^*(n)$</th><th>Lean 4 Theorem</th></tr>
  </thead>
  <tbody>
    <tr><td>$6$</td><td>$2^1 \cdot 3$</td><td>$3 \cdot 4 = 12 = 2 \cdot 6$</td><td><code>flat_unitary_two_perfect_6</code></td></tr>
    <tr><td>$60$</td><td>$2^2 \cdot 3 \cdot 5$</td><td>$5 \cdot 4 \cdot 6 = 120 = 2 \cdot 60$</td><td><code>flat_unitary_two_perfect_60</code></td></tr>
    <tr><td>$87{,}360$</td><td>$2^6 \cdot 3 \cdot 5 \cdot 7 \cdot 13$</td><td>$65 \cdot 4 \cdot 6 \cdot 8 \cdot 14 = 174{,}720 = 2 \cdot 87{,}360$</td><td><code>flat_unitary_two_perfect_87360</code></td></tr>
  </tbody>
</table>

<table>
  <caption>Table 2. Mapping between paper results and verified Lean 4 theorems in <code>FlatUnitaryMultiperfect.lean</code>.</caption>
  <thead>
    <tr><th>Paper Result</th><th>Lean 4 Theorem</th><th>Axioms Used</th></tr>
  </thead>
  <tbody>
    <tr><td>Section 2 (Unitary multiplicativity)</td><td><code>sigmaStar_pow_two_pos</code>, <code>sigmaStar_mul_prime</code>, <code>sigmaStar_flat_pos</code>, <code>sigmaStar_flat_zero</code></td><td>Standard core only</td></tr>
    <tr><td>Lemma 2.1 (Drops &amp; prime caps)</td><td><code>F_odd_dvd_drop_sharp</code>, <code>cap_5</code>, <code>cap_11</code></td><td>Standard core only</td></tr>
    <tr><td>Lemma 2.2 (Mersenne bound $B/2$)</td><td><code>tail_weierstrass_bound</code>, <code>mersenne_bound_full</code>, <code>unitary_master_ineq_subset</code></td><td>Standard core only</td></tr>
    <tr><td>Lemma 2.3 (Modular lockouts)</td><td><code>lockout_unitary_3</code>, <code>lockout_unitary_5</code>, <code>lockout_unitary_11</code></td><td>Standard core only</td></tr>
    <tr><td>Lemma 2.4 ($a = 0$) &amp; $k \ne 3$</td><td><code>a_zero_forces_one</code>, <code>k_values_of_F_le_2</code>, <code>not_k_eq_3</code></td><td>Standard core only</td></tr>
    <tr><td>Theorem 1.1 (Main bound &amp; sharpness)</td><td><code>flat_unitary_abundancy_le_two</code>, <code>flat_unitary_k_eq_one</code>, <code>flat_unitary_abundancy_sharp</code></td><td>Standard core only</td></tr>
  </tbody>
</table>

<h2>References</h2>
<div class="bib">
  <p>[1] S. W. Graham, <em>Unitary perfect numbers with squarefree odd part</em>, Fibonacci Quart. <strong>27</strong> (1989), no. 4, 317&ndash;322.</p>
  <p>[2] P. Hagis, Jr., <em>Lower bounds for unitary multiperfect numbers</em>, Fibonacci Quart. <strong>22</strong> (1984), no. 2, 140&ndash;143.</p>
  <p>[3] J. Basdekis, <em>A bound on the abundancy of flat multiperfect numbers</em>, Figshare preprint (December 2026), DOI: <a href="https://doi.org/10.6084/m9.figshare.35304808">10.6084/m9.figshare.35304808</a>.</p>
  <p>[4] U. Rathod, <em>Proof of Zhou's Conjecture on the Abundancy of Flat Multiperfect Numbers</em>, Zenodo (January 2027), DOI: <a href="https://doi.org/10.5281/zenodo.25865935">10.5281/zenodo.25865935</a>.</p>
  <p>[5] Q. Zhou, <em>Multiply perfect numbers of low abundancy</em>, Ph.D. thesis, University of Waikato (2010), Handle: <a href="https://hdl.handle.net/10289/4138">10289/4138</a>.</p>
</div>

</div>
</body>
</html>`;

fs.writeFileSync(HTML_PATH, html, 'utf8');
console.log("HTML written:", HTML_PATH);

const edgePath = "C:\\Program Files (x86)\\Microsoft\\Edge\\Application\\msedge.exe";
const profileDir = path.join(SCRATCH_DIR, "edge_unitary_pdf_profile");
const cmd = `"${edgePath}" --headless --disable-gpu --user-data-dir="${profileDir}" --run-all-compositor-stages-before-draw --virtual-time-budget=12000 --no-pdf-header-footer --print-to-pdf="${PDF_PATH}" "${HTML_PATH}"`;
execSync(cmd, { stdio: 'inherit' });
const stat = fs.statSync(PDF_PATH);
console.log(`PDF written: ${PDF_PATH} (${stat.size} bytes)`);
