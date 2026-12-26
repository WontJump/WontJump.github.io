---
layout: page
title: Dolor
permalink: /writing/
description: Lorem ipsum dolor sit amet, consectetur adipiscing elit.
---

<p class="page-intro">Lorem ipsum dolor sit amet, consectetur adipiscing elit.</p>

<ul class="post-list">
{% for post in site.posts %}
  <li><time datetime="{{ post.date | date_to_xmlschema }}">{{ post.date | date: "%d %b %Y" }}</time> <span aria-hidden="true">»</span> <a href="{{ post.url | relative_url }}">{{ post.title }}</a></li>
{% endfor %}
</ul>
