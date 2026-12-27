---
layout: default
title: Will Jump
description: Willem (Will) Jump is a PhD student in theoretical computer science at the University of Birmingham, working on probability, computation and category theory.
---

<div hidden>
<a class="court" id="scene" href="{{ '/pong/' | relative_url }}"></a>
<p class="court-note"><span id="scene-say"></span> <button id="scene-stop" hidden>Pause</button> <a class="go" id="scene-go" href="{{ '/pong/' | relative_url }}"></a></p>
</div>
<script src="{{ '/assets/js/home.js' | relative_url }}?v={{ site.time | date: '%s' }}" data-root="{{ '/' | relative_url }}" data-v="{{ site.time | date: '%s' }}"></script>

<h1 class="section">Categorical Computing</h1>

<ul class="post-list">
  <li><time datetime="2026-12-27">27 Dec 2026</time> <a href="{{ '/computer/' | relative_url }}">The Hom Computer</a></li>
  <li><time datetime="2026-12-27">27 Dec 2026</time> <a href="{{ '/road-map/' | relative_url }}">Road map for the Hom Computer</a></li>
</ul>

<h2 class="section">Miscellaneous</h2>

<ul class="post-list">
  <li><time datetime="2026-12-26">26 Dec 2026</time> <a href="{{ '/pong/' | relative_url }}">Cloud Pong: play without seeing the ball</a></li>
  <li><time datetime="2026-12-26">26 Dec 2026</time> <a href="{{ '/probability-map/' | relative_url }}">What probability theory is for</a></li>
  <li><time datetime="2026-12-26">26 Dec 2026</time> <a href="{{ '/track-b-map/' | relative_url }}">What Track B theoretical computer science is for</a></li>
  <li><time datetime="2026-12-15">15 Dec 2026</time> <a href="{{ '/zigzag/' | relative_url }}">Zigzag: prove category theory by pulling strings</a></li>
</ul>

<h2 class="section">Blog Posts</h2>

<ul class="post-list">
{% for post in site.posts %}
  <li><time datetime="{{ post.date | date_to_xmlschema }}">{{ post.date | date: "%d %b %Y" }}</time> <a href="{{ post.url | relative_url }}">{{ post.title }}</a></li>
{% endfor %}
</ul>
