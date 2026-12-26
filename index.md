---
layout: default
title: Will Jump
description: Willem (Will) Jump is a PhD student in theoretical computer science at the University of Birmingham, working on probability, computation and category theory.
---

<a class="court" href="{{ '/pong/' | relative_url }}" aria-label="Play Cloud Pong"><canvas id="mini" role="img" aria-label="Two computers playing Pong. The ball is shown only as a cloud of places it could be."></canvas></a>
<p class="court-note"><span>Two computers playing Pong. Neither can see the ball. <a href="{{ '/pong/' | relative_url }}">Play it yourself</a></span> <button id="mini-stop" hidden>Pause</button></p>

<h1 class="section">Miscellaneous</h1>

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

<script src="{{ '/pong/engine.js' | relative_url }}?v={{ site.time | date: '%s' }}"></script>
<script src="{{ '/pong/mini.js' | relative_url }}?v={{ site.time | date: '%s' }}"></script>
